import Cache.Requests
open Cache IO Hashing Requests System in
def main (args : List String) : IO Unit := CacheM.run do
  let roots ← parseArgs ("get" :: args)
  let memo ← getHashMemo roots
  let m ← memo.filterByRootModules roots.keys
  validateLeanTar
  downloadFiles MATHLIBREPO m false true (warnOnMissing := true)
  IO.unpackCache m false
