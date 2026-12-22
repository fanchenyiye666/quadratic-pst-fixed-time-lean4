# 指定时刻与首次时刻的完美态传输 · Lean 4

本目录是可独立构建的 Lake 工程 `ternaryPST`。从 [Paper.lean](Paper.lean) 读起。四条定理的书面结论都在这个文件内。整张图的演化使用 Mathlib 的 `SimpleGraph.adjMatrix ℂ` 和 `NormedSpace.exp ℂ`。

| 定理 | 可检查的结论 |
| --- | --- |
| [Paper.ternary_interface](Paper.lean#L13) | 任意满足 `Good` 的旧层都能延伸。新层高度至多 $12d$，矩阵元素至多 26，行列等式同时成立。 |
| [Paper.fixed_time](Paper.lean#L25) | 所有 $d\ge 2$，距离恰为 $d$，阶至多 $(1+212(3^{15})^2)d^2$，在 $\pi/2$ 获得相位 $(-\mathrm i)^d$。 |
| [Paper.proposition_P](Paper.lean#L39) | 直接给出 $\exists C\;\forall d\ge2$ 的命题 P，单位相位为存在量词下的见证。 |
| [Paper.first_time](Paper.lean#L53) | 阶至多 $(2+424(3^{15})^2)d^2$。在 $\pi/2$ 有所需的传输，且每个更早的正实时间、任意顶点对和任意单位相位都不满足传输等式。 |

## 复核

使用 Lean 4.24.0、Git、[固定版本的 Mathlib](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) 和清单中其余依赖。保留 `lean-toolchain` 与 `lake-manifest.json`。在此目录的 PowerShell 7 中运行

```powershell
pwsh -NoProfile -File ./verify.ps1 -Fresh
```

`-Fresh` 仅清理本包的构建产物，可省略以增量复核。脚本扫描数学源码，将编译警告视为失败，检查各依赖的 Git 版本与已跟踪文件，运行公理审计和内核重放，并在末尾输出 SHA-256。看到最后的 `Verification passed` 才说明整套检查结束。[本机记录](verification.txt) 保留了定理类型、常数、所用公理、重放结果和哈希。

首次在新机器复现时，先安装 elan 和 Git，在本目录中按清单取得依赖。可用以下 PowerShell 命令只下载所需 Mathlib 模块及其依赖的缓存。已备齐缓存的本机可以直接运行复核。

```powershell
$modules = Get-ChildItem -LiteralPath PST -Filter '*.lean' |
    Select-String -Pattern '^import (Mathlib\.\S+)' |
    ForEach-Object { $_.Matches[0].Groups[1].Value } | Sort-Object -Unique
lake exe cache get @modules
```

本机准备缓存时，常规下载在获取 ProofWidgets 发行包时报告错误。已使用锁定版本的 Mathlib 缓存接口直接获取并解包模块。若同样遇到该发行包错误，且 Git 依赖及缓存程序已就绪，可沿用上一步的 `$modules` 运行

```powershell
lake build cache
lake env lean --run tools/FetchCache.lean @modules
```

工具只负责准备依赖，不被数学证明导入。其余平台只需在依赖就绪后按顺序执行以下三个核心命令。

```sh
lake --wfail build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

## 如何读证明

1. [Layer](PST/Layer.lean) 用非负整数指数表示每一行。相同指数可重复。条件 `Good` 同时要求平方范数、最高指数和各面额重数。矩阵 `Block` 的同一见证同时满足两方向的加权等式。层宽中的除法是自然数下取整。
2. [Scale](PST/Scale.lean) 给出新层最高面额及双向预算界。[Stages](PST/Stages.lean) 定义每轮开头的库存和余量。[Induction](PST/Induction.lean) 的 `next_history` 先证余数可支付的必要条件，再用 [Make](PST/Make.lean) 构造完整矩阵。最后由 [Pay](PST/Pay.lean) 逐行证明库存充足，`carry_mass` 才将余额转入下一轮。
3. [Coins](PST/Coins.lean) 对令牌副本逐个编号，校正余数并装包。[Expansion](PST/Expansion.lean) 和 [Budgets](PST/Budgets.lean) 用三元组与轮转填空。[Charge](PST/Charge.lean) 控制低层总列数。[Exchange](PST/Exchange.lean) 逐层三合一，在顶端再合并为目标列。[Join](PST/Join.lean) 拼接出完整的延伸。
4. [Upper](PST/Upper.lean) 迭代后反射得到偶数距离的分层证书。[Clones](PST/Clones.lean) 对内部点取 729 个副本，端点保持单点。邻接作用的倍率为 $3^{15}$。[Fixed](PST/Fixed.lean) 单算两个端层的规模，并用 [Dynamics](PST/Dynamics.lean) 的轨道精确计算 $\pi/2$ 处相位。
5. [Walk](PST/Walk.lean) 证明笛卡尔积的演化分解。[Bit](PST/Bit.lean) 和 [Lift](PST/Lift.lean) 利用 $K_2$ 的两个非零分量排除更早的点态传输。[Family](PST/Family.lean) 处理两种奇偶性和 $d=2$ 的四边形。

## 验证边界与归属

[Audit.lean](Audit.lean) 遍历本项目全部模块的声明和传递依赖，公理白名单只含 `propext`、`Classical.choice`、`Quot.sound`。[Replay.lean](Replay.lean) 在只导入外部依赖的新环境中用同一 Lean 内核重放本项目。它检查所有安全常量，发现不安全或部分定义会失败。重复生成的同名等式按名称去重。两份脚本都不会被证明导入。

证明使用经典选择，给出存在性。没有生成规模巨大的邻接表，也没有把首次时刻的结论解释为单位倍率的商矩阵。上游代码、许可证、改写范围与本项目新增文件见 [NOTICE.md](NOTICE.md) 和 [LICENSE](LICENSE)。
