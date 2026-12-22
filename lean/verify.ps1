# Run from any directory with PowerShell 7 or later.
[CmdletBinding()]
param([switch]$Fresh)
$ErrorActionPreference = 'Stop'
$previousThreads = $env:LEAN_NUM_THREADS
Push-Location -LiteralPath $PSScriptRoot
try {
    if (-not $env:LEAN_NUM_THREADS) { $env:LEAN_NUM_THREADS = '4' }
    function Invoke-PSTCheck([string]$Tool, [string[]]$Arguments) {
        Write-Output ("> {0} {1}" -f $Tool, ($Arguments -join ' '))
        & $Tool @Arguments 2>&1 | ForEach-Object { "$_" }
        if ($LASTEXITCODE -ne 0) { throw "$Tool failed with code $LASTEXITCODE" }
    }
    Write-Output ("Start " + (Get-Date -Format o))
    Invoke-PSTCheck 'lean' @('--version')
    Invoke-PSTCheck 'lake' @('--version')
    $package = Get-Content -Raw -LiteralPath 'lake-manifest.json' | ConvertFrom-Json
    $mathlib = $package.packages | Where-Object { $_.name -eq 'mathlib' }
    Write-Output ("Mathlib revision in the manifest " + $mathlib.rev)
    $sources = @('Paper.lean','PST.lean') + @(Get-ChildItem -LiteralPath PST -Filter '*.lean' -File |
        Sort-Object Name | ForEach-Object { 'PST/' + $_.Name })
    $files = $sources + @('lean-toolchain','lakefile.toml','lake-manifest.json',
        'Audit.lean','Replay.lean','verify.ps1')
    $hashes = @{}
    foreach ($file in $files) {
        $hashes[$file] = (Get-FileHash -Algorithm SHA256 -LiteralPath $file).Hash
    }
    $bad = Select-String -LiteralPath $sources -CaseSensitive -Pattern '\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|implemented_by|extern)\b'
    if ($bad) { throw ("Source check failed " + ($bad -join [Environment]::NewLine)) }
    Write-Output ("Source scan passed for " + $sources.Count + " mathematical modules.")
    if ($Fresh) {
        if ($package.name -ne 'ternaryPST') { throw 'Unexpected root package' }
        # Limit the rebuild to this project, preserving the external packages.
        Invoke-PSTCheck 'lake' @('clean','ternaryPST')
    }
    Invoke-PSTCheck 'lake' @('--wfail','build')
    foreach ($dep in $package.packages) {
        $path = Join-Path '.lake/packages' $dep.name
        $actual = git -C $path rev-parse HEAD
        if ($LASTEXITCODE -ne 0 -or $actual -ne $dep.rev) { throw "Dependency mismatch in $path" }
        $status = git -C $path status --porcelain --untracked-files=no
        if ($LASTEXITCODE -ne 0 -or $status) { throw "Tracked dependency files changed in $path" }
        Write-Output ("Checked " + $dep.name + " " + $actual)
    }
    Invoke-PSTCheck 'lake' @('env','lean','Audit.lean')
    Invoke-PSTCheck 'lake' @('env','lean','--run','Replay.lean')
    Write-Output "SHA256"
    foreach ($file in $files) {
        $current = (Get-FileHash -Algorithm SHA256 -LiteralPath $file).Hash
        if ($current -ne $hashes[$file]) { throw "File changed during verification $file" }
        Write-Output ("$current  $file")
    }
    Write-Output ("Verification passed " + (Get-Date -Format o))
} finally {
    $env:LEAN_NUM_THREADS = $previousThreads
    Pop-Location
}
