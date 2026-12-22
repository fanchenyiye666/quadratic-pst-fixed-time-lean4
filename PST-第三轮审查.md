# PST 第三轮审查 · Lean 4 形式化

2026-12-23 · 本机 Windows · [定理源码](lean/Paper.lean) · [工程说明](lean/README.md) · [验证记录](lean/verification.txt)

## 结论

三进制接口、命题 P 和全图首次传输加强在 Lean 4.24.0 中成立。没有发现要求缩小旧层范围或修改命题 P 的数学漏洞。复查入口是 [Paper.lean](lean/Paper.lean)，具体构造与 [第二轮草稿](PST-完整证明草稿.md) 的对应关系如下。

| 草稿 | 形式化结论 | 关键内容 |
| --- | --- | --- |
| §§1–5 | [Paper.ternary_interface](lean/Paper.lean#L13) | 任意合法旧层、同一矩阵两方向等式、逐项上界 26、高度和层宽 |
| §6 | [PST.even_fixed](lean/PST/Family.lean) | 偶数基图的端点距离、连通性、阶数和精确相位 |
| §7 | [Paper.fixed_time](lean/Paper.lean#L25)、[Paper.proposition_P](lean/Paper.lean#L39) | 统一常数、任意自然距离 $d\ge2$、单位相位、指定时刻 |
| §8 | [Paper.first_time](lean/Paper.lean#L53) | 指定传输成立，严格早于 $\pi/2$ 的每个正实时间，整张图都没有 PST |

$k=3^{15}=14\,348\,907$。指定时刻常数 $C_0=1+212 k^2=43\,648\,920\,004\,065\,589$。首次时刻常数 $C=2+424 k^2=87\,297\,840\,008\,131\,178$。两个结果都保留了原定的 $d^2$ 和相位 $(-\mathrm i)^d$。主定理直接量化 $C$ 后再量化 $d$。

## 对抗性核查

### 接口的输入是否被悄悄收紧

[Layer.lean](lean/PST/Layer.lean) 令 $f.w(x)=3^{f.e(x)}$。向量中重复面额由不同的行索引表示。$f.K$ 是最高指数。逐指数的正重数下界保证每个面额都出现。$f.K=0$ 时唯一面额是 1。指数上界、重数上下界、最高面额重数与平方范数构成全部输入限制。没有预先给出长度界，亦无前一层可达性前提。

公开接口对所有 $2\le i,\ 2i\le d$ 都成立，因而覆盖原来要求的偶数距离情形。矩阵取值于自然数，自带非负性。层宽中的 $2\dim f/9$ 是下取整，满足实数形式的原界。实际使用中，[leaves_good](lean/PST/Assembly.lean) 证明全 1 的第一层合格，[chain](lean/PST/Upper.lean) 迭代，接口不会因没有合法输入而空真。

### 库存、整除和同时实现

在 [Induction.lean](lean/PST/Induction.lean) 中，当前库存 $P$ 以 $3^j$ 为单位，剩余平方范数 $r$ 以 $9^j$ 为单位。先证明 $P_x\bmod3\ne0$ 蕴含 $27w_x\le 9i\,3^j$。小容量 $9i\,3^j<27$ 的情形在 [Charge.lean](lean/PST/Charge.lean) 单独排除必交量。

[Coins.lean](lean/PST/Coins.lean) 的贪心引理用到了一个容易漏掉的条件。中间每个更高面额须有两个不同的可用副本。这里以行号和副本序号共同标记。某行库存至少 6 就能提供两个不同的三元组。这样的库存来自已完成各轮的扣款界，未借用本轮结束状态。

[Make.lean](lean/PST/Make.lean) 构造同一个 $A+3B$。$A$ 安置必交量和校正三元组，$B$ 填剩余容量。低于填充起始面额的行不再从 $B$ 取数，库存富余者用量至多 8，其余用量不超过库存且库存至多 26。其他行的逐格上界为 $2+3\cdot8=26$。随后 [Pay.lean](lean/PST/Pay.lean) 依据当前请求与先前历史证明每行付得起。只有在此之后才推出
$$
P_x=\operatorname{use}_x+3P'_x,\qquad r=n+9r'.
$$
这里先由质量守恒证明 $n\le r$ 再确定 $r'$，避免自然数截断减法掩盖透支。下一轮的构造不参与本轮付款证明。

### 顶层合并与去权

[Exchange.lean](lean/PST/Exchange.lean) 中，若重数上界 $q=\lfloor\beta w/b\rfloor<27$，任一颜色的总数已经不超过 26。否则利用新加入的单色对象和库存下界证明 $6q<N$，其中 $N$ 是本轮对象数。冲突交换按三元组分组。最终按 $h$ 合并另用 $2q<n$，此处 $n$ 指顶层目标列数。整个过程守恒的是颜色重数。最高指数为 0 时没有中间三合一操作。

[Clones.lean](lean/PST/Clones.lean) 用 729 个副本和循环邻接规则实现内部块，两个端点各保留一个顶点。最终对象为 Mathlib 的有限简单无向图。公开结论中的矩阵是零对角、边取 1、非边取 0 的邻接矩阵。量子演化直接写作 $\exp(-\mathrm i t A_G)e_u$。不存在对最终邻接矩阵的额外物理缩放。

### 是否混淆指定时间和首次时间

[Fixed.lean](lean/PST/Fixed.lean) 对偶数基图用 $k\equiv3\bmod4$ 和 $d$ 为偶数得到 $\pi/2$ 处相位。原通用轨道还可给出更早的传输时刻 $\pi/(2k)$，因此不能用偶数基图的指定时刻直接证明首次时刻。

[Walk.lean](lean/PST/Walk.lean) 通过微分和解的唯一性证明任意两个有限简单图的积演化。证明允许因子倍率不同。[Lift.lean](lean/PST/Lift.lean) 用目标的另一副本排除更早时间。若 $0<t<\pi/2$，单边因子的 $\cos t$ 和 $-\mathrm i\sin t$ 都非零。假设状态仅支撑在 $(y,b)$，那么 $(y,\neg b)$ 处为零迫使原图在 $y$ 处的分量为零，继而目标分量也为零。这与任意非零目标相位矛盾。该证明无需加入酉性假设，且允许起点和终点重合。

[Family.lean](lean/PST/Family.lean) 先构造指定时刻族 $G_d$。加强族取 $G_{d-1}\square K_2$，$d=2$ 则用 $K_2\square K_2$。每张最终图只附加一个或两个单边因子，未对加强族逐距离递归翻倍。

## 复核与边界

本地于 2026-12-23 00:57:33 至 01:00:45（UTC+8）执行 `pwsh -NoProfile -File ./verify.ps1 -Fresh`，退出码为 0。构建清理仅限本项目，外部库使用固定版本。9 个 Git 依赖的实际提交均与清单一致，已跟踪文件无修改。全量重建的 32 个数学模块均无编译警告。脚本同时复核了源码、配置及验证文件在运行前后的 SHA-256。完整输出见 [verification.txt](lean/verification.txt)。

- [Audit.lean](lean/Audit.lean) 遍历 862 条声明记录，包含私有声明。传递依赖中的公理只有 Lean 的标准项 `propext`、`Classical.choice`、`Quot.sound`。数学源码未使用证明占位、额外公理或原生判定绕过。
- [Replay.lean](lean/Replay.lean) 在外部依赖组成的新环境中重放证明。6 条重名记录是由不同模块触发的等式定理，去重后 856 个常量全部通过。早期递归求和产生的执行辅助定义已用有限和消除，最终没有跳过任何不安全或部分定义。
- 本轮复核使用同一个 Lean 内核和锁定的 Mathlib。首次准备依赖时，ProofWidgets 发行包步骤报错，改用 Mathlib 自带的缓存接口获取依赖。本机最终构建和复核已成功。缓存辅助程序在数学导入链外，详见 [复现说明](lean/README.md)。

原作者仓库位于 [upstream](upstream/README.md)，核对提交为 [8f0e64b](https://github.com/frederico-cancado/quadraticPST/tree/8f0e64b582368ae7b08c6829145a46536c97c645)。它提供二进制路线和证明基础设施。改写和新增工作在独立的 [lean](lean/README.md) 目录。具体文件归属见 [NOTICE.md](lean/NOTICE.md)。没有改动原仓库，没有投稿或对外发布。

本轮交付形式化存在性证明，使用经典选择。没有构建可运行的大图生成器。内核核验针对上述形式化陈述，不代替对论文措辞、贡献归属和研究优先权的独立复核。单位倍率 $J_d$ 与最优常数仍是独立问题。

**建议。** 本轮目标已达到。下一步优先请独立审读者对照 [Paper.lean](lean/Paper.lean) 和 [Layer.lean](lean/PST/Layer.lean) 检查陈述与原题的一致性，并在另一台机器按固定清单复核。无需为命题 P 继续增加构造假设。
