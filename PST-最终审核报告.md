# PST 最终审核报告 · 终稿整理与全项目验收

2026-12-23 · 本机 Windows · [论文终稿 PDF](paper/main.pdf) · [论文源码](paper/main.tex) · [Lean 4 入口](lean/Paper.lean) · [独立规约核验](round4/Specification.lean)

## 1　总评结论

**审核结论：通过（PASS · 终稿就绪）。**

本项目证明了：存在绝对常数 $C_0 = 1 + 212 \cdot 3^{30} = 43\,648\,920\,004\,065\,589$ 与 $C = 2C_0 = 87\,297\,840\,008\,131\,178$，使得对任意整数 $d \ge 2$，均存在有限、连通、简单、无向、无权图 $G_d$（至多 $C_0 d^2$ 个顶点）与 $T_d$（至多 $C d^2$ 个顶点）及其距离恰为 $d$ 的顶点对 $(u, v)$，在标准 $0/1$ 邻接矩阵连续时间量子行走下满足

$$
U(\pi/2)e_u = (-\mathrm{i})^d e_v,
$$

且对 $T_d$ 而言，对任意 $0 < t < \pi/2$、任意顶点对 $(x,y)$（含 $x=y$）及任意单位相位 $|\gamma|=1$，均有 $U_{T_d}(t)e_x \ne \gamma e_y$。这完整回答了 Cançado、Coutinho 与 Spier（Hexagon 2612.02692v1，第 7 节）提出的 $\pi/2$ 指定时刻二次规模问题，并给出了全图严格首次时刻为 $\pi/2$ 的加强结论。

本次终稿整理与最终审核完成以下全部工作：
1. **数学证明逐行终审**：逐式复核全部定理、引理（Theorem 1、Lemma 2、Proposition 3、Lemma 4、Lemma 5、Lemma 6）及所有常数与边界情形，并用 Python 有理数精确算术独立验证论文中每一处数值不等式。未发现任何数学漏洞或隐蔽条件收紧。
2. **Lean 4 形式化与归档全量复核**：本机重新运行 `lean/verify.ps1` 与 `round4/Specification.lean`，核对 32 个数学模块全部零警告编译、9 个锁定外部依赖无改动、862 条声明记录公理审计仅依赖 Lean 标准三公理 `[propext, Classical.choice, Quot.sound]`、856 个去重安全非部分常量内核重放通过，以及 `PST-Lean4-第三轮.zip` 与磁盘 `lean/` 目录及 `lean/verification.txt` 的全部 38 个 SHA-256 哈希完全一致。
3. **Python 有限自检复核**：本机带断言重跑 `pst_probe.py`、`pst_round1_check.py` 与 `pst_round2_check.py`，全部退出码为 0。
4. **论文终稿整理与排版审校**：去除初稿中的 `PRIVATE DRAFT` 标记，补充 MSC 2020 分类号、关键词、显式常数、关键边界论证说明与完整定理-Lean 映射表（Table 1），修复 `lake --wfail build` 的连字号渲染缺陷和表格超宽问题。编译产出 11 页终稿 PDF（[paper/main.pdf](paper/main.pdf) 及同步备份 [round4/output/pdf/manuscript.pdf](round4/output/pdf/manuscript.pdf)），日志零错误、零警告、零 Overfull/Underfull 框，并完成全部 11 页逐页视觉检查。
5. **文献与归属核查**：核验全部 7 条参考文献的作者、题名、DOI/arXiv/Hexagon/Zenodo/GitHub 标识及引用编号，保留上游 Apache 2.0 许可、代码改动说明及透明的 AI 辅助披露。

---

## 2　论文初稿到终稿的整理记录

原始初稿为 [round4/manuscript.tex](round4/manuscript.tex)（曾仅输出至临时目录 `round4/tmp/pdfs/manuscript.pdf`，`round4/output/pdf/` 为空）。本次终稿定版在 [paper/main.tex](paper/main.tex) 与 [paper/main.pdf](paper/main.pdf)（并已同步更新 `round4/manuscript.tex` 与 `round4/output/pdf/manuscript.pdf`），核心修改如下：

| 类别 | 初稿状态 | 终稿整理结果 |
|---|---|---|
| 文档元信息与版面 | 顶部与页眉标注 `PRIVATE DRAFT` / `Private draft`；PDF 元信息含 `Private mathematical draft` | 移除草稿标记，改为规范学术预印本眉脚、添加 MSC 2020（`05C50, 81P68`）及关键词，完善 PDF 元信息 |
| 显式常数与边界细节 | 定理 1 仅给表达式；$T_2$ 仅一句带过；第 4–6 节数处不等式跳转较紧凑 | 补全 $k, C_0, C$ 精确十进制值；明示 $K_2$ 顶点标号 $\{0,1\}$ 与 $T_2$ 阶数/相位；补齐 Lemma 2 有限简单图前提、Lemma 4 不依赖 $d$ 奇偶性的说明、§4.1 的 $H \ge 1$ 与 $\sqrt{\alpha\beta}$ 上下界、§5.1–§5.3 的必交令牌/装包容量/非合格行处理及 §6.2 高度界出处 |
| 图表规范 | Figure 1 未置入 `figure` 浮动环境且正文未引用；第 7 节表格无编号标题且覆盖不完整 | Figure 1 规范化为带 `\label{fig:fibres}` 的浮动图并在正文引用；新增规范编号的 Table 1（`\label{tab:lean}`），覆盖全部主要引理/命题/定理及 `Specification.lean` 对应声明 |
| 排版缺陷修复 | 终稿首次编译检出 `lake --wfail build` 被渲染成单连字号 `lake -wfail build` 及 Table 1 超宽 | 使用 `lake {-}{-}wfail build` 修复双连字符渲染；调整 Table 1 字号与列间距并保护首页大常数换行，复编后日志实现 **0 Warning、0 Overfull/Underfull hbox** |
| 交付目录整理 | 缺少顶层 `paper/` 与项目说明 `README.md`；`round4/output/pdf/` 为空 | 建立规范 [paper/](paper/) 交付目录（`main.tex`, `main.pdf`, `fibres.pdf`, `figure.py`），填充 `round4/output/pdf/manuscript.pdf`，并补充顶层 [README.md](README.md) |

---

## 3　全项目多维审核清单

### 3.1　数学证明与常数核验

通过逐节审读论文与独立 Python 精确有理数验算（`fractions.Fraction`），逐项核实如下：

- **演化归约（Lemma 2）**：正权重局部等式 $\sum_{y\sim x, y\in V_{j-1}} w_y = kjw_x$ 与 $\sum_{y\sim x, y\in V_{j+1}} w_y = k(d-j)w_x$ 既强制连通性与 $\dist_G(u,v)=d$，又直接通过线性微分方程解的唯一性给出整条演化轨迹 $(U_G(t)e_u)_x = \frac{w_x}{w_u}(-\mathrm{i}\sin kt)^j(\cos kt)^{d-j}$，规避了仅凭压缩矩阵 $S^{\mathsf T}AS$ 误推演化的经典陷阱。
- **奇偶距离与全图首次时刻（Theorem 1）**：$k = 3^{15} \equiv 3 \pmod 4 \implies \sin(k\pi/2) = -1$，偶数 $d$ 相位为 $\mathrm{i}^d = (-\mathrm{i})^d$。$G_d$（奇偶分支）均满足 $|V(G_d)| \le C_0 d^2$；$T_2 = K_2 \square K_2$（4 点，距离 2，相位 $-1$）及 $T_d = G_{d-1}\square K_2$（$d\ge 3$，至多附加两个 $K_2$ 因子，不递归翻倍）满足 $|V(T_d)| \le C d^2$。对 $0 < t < \pi/2$，单边因子两分量 $\cos t$ 与 $-\mathrm{i}\sin t$ 均非零，故任意 $(x,a)\to(y,b)$（含回归自身 $x=y, a=b$）均不可能在更早时刻发生 PST。
- **三进制接口与无循环依赖归纳（Lemma 4，§§4–6）**：
  - 宽度归纳余量：$\frac{2\cdot 106}{9} + 81 + \frac{12(s+9)}{s^2} \approx 104.5556 < 106$。
  - 次大面额总请求与成本：$\frac{5}{2s^2} + \frac{456}{s} \approx 8.58\times 10^{-4} < \frac{1}{1000}$，且 $\frac{3}{2000} < \frac{1}{144} \le \frac{\beta}{8M}$。
  - 小面额库存界：$x \ge 27$ 时 $P_v \ge \frac{7}{8}x - 4 \ge \frac{1}{2}x \ge \frac{27}{2} > 6$，保证校正阶段每层仅一行即可提供至少 2 组不同三元组，单行合计至多 $2 + 3\cdot 2 = 8$ 枚；$x < 27$ 时整行库存至多 26 枚。
  - 最大面额 $w=F$：总请求上界 $5 + \frac{3(s+9)}{s} + 486 \approx 494.00005 < 500$，而可用库存至少 $s/9 - 250 = 58\,799 > 500$；单列请求数至多 $M/s < M \le c_F$，循环连续段保证单格至多 $2 + 3 = 5$ 枚。
  - 装包与剩余容量：选中总重 $T + 3y < T + 3u \le T + L/6 < n_b L/2$，最轻列负荷始终 $< L/2$，加一包（至多 $L/6$）后仍 $< 2L/3 < L$。
  - 顶层交换（Lemma 6）：$x_w < 27$ 时任一参战颜色全部余量至多 26 枚；$x_w \ge 27$ 时原生单色令牌数 $N_w \ge s x_w / 2 > 6 x_w$；末步 $w=F$ 时 $2p \le 18M/s < M < n \implies nh > 2hp$，冲突度估计 $\deg X \le \sum_{v\in \supp X} P_v \le x_w$ 允许内部已有重色。
  - 纤维去权（Proposition 3）：内部块 $q = 27$，对称规则 $(a+b)\bmod 729 < 27c$ 满足 $27c \le 702 < 729$；端点保持单点并全连相邻纤维，权重乘 $q$ 后与内部纤维形成统一倍率 $k = qs = 3^{15}$。

### 3.2　Lean 4 形式化与规约一致性核验

于 2026-12-23 01:33–01:35（UTC+8）在本机重新执行完整形式化审计（所有核心 `lean/` 文件保持第三轮验证哈希零修改）：

| 检查项 | 执行命令 / 范围 | 实测结果 |
|---|---|---|
| 源码违禁词扫描 | `lean/verify.ps1`（32 个数学模块） | **PASS**（零 `sorry`/`sorryAx`/`admit`/`axiom`/`unsafe`/`partial`/`native_decide`/`implemented_by`/`extern`） |
| 零警告编译 | `lake --wfail build`（Lean 4.24.0 + Mathlib v4.24.0 `f897ebcf`） | **PASS**（2379 jobs，0 warning） |
| 外部依赖锁定 | 9 个 Git 依赖（`mathlib` 等）的 `HEAD` 与工作区状态 | **PASS**（9/9 提交精确匹配且无跟踪文件修改） |
| 全量公理审计 | `lake env lean Audit.lean`（32 模块，862 条声明含私有声明） | **PASS**（传递公理仅为 `[propext, Quot.sound, Classical.choice]`） |
| 独立内核重放 | `lake env lean --run Replay.lean` | **PASS**（856 个去重安全非部分常量全部通过，6 条同名等式引理去重，无不安全/部分定义） |
| 归档完整性 | `PST-Lean4-第三轮.zip` vs `lean/` vs `lean/verification.txt` | **PASS**（全部 38 个文件 SHA-256 与压缩包 `bf4e82eb...` 逐字节一致） |
| 独立纯矩阵规约 | `lake env lean ../round4/Specification.lean` | **PASS**（`Review.matrix_form`, `Review.raw_link`, `Review.series`, `Review.inputs`, `Review.unit_case` 全部仅依赖标准三公理） |

**规约对齐核查结果**：
- `Paper.ternary_interface` 对所有 $2\le i,\ 2i\le d$ 成立（比论文 Lemma 4 的偶数 $d$ 略强，方向安全），层宽使用自然数下取整 $\lfloor 2N(f)/9\rfloor$（强于实数版）。
- `Review.matrix_form` 完全消除 `SimpleGraph` 与自定义 `Layer`/`Good` 谓词，仅以有限类型 $X$、对称零对角 $0/1$ 矩阵 $A$、矩阵幂 $A^n$ 定义连通与整数距离 $d \in \mathbb{Z}\ (d\ge 2)$，并以 `NormedSpace.exp` 给出精确 $\pi/2$ 传输与全局无更早 PST；`Review.series` 另证 `NormedSpace.exp` 恰等于标准收敛幂级数。
- `Review.inputs` 与 `Review.unit_case` 排除接口引理空真可能。
- **环境适配备注（轻微）**：`lean/README.md` 与 `lean/verify.ps1` 注释建议用 PowerShell 7（`pwsh`）运行，但本机未在 `PATH` 安装 `pwsh`，使用 Windows 自带 PowerShell 5.1（`powershell -NoProfile -ExecutionPolicy Bypass -File ./verify.ps1`）实测完全兼容并顺利通过。为保持 `lean/verify.ps1` 的已归档 SHA-256 哈希不被破坏，不修改 `lean/` 内脚本，仅在此及项目 `README.md` 中注明。

### 3.3　Python 有限自检与算术交叉验证

于 2026-12-23 在本机带断言重跑全部三份历史验证脚本（Python 3，无 `-O`）：
- `python -B .\pst_probe.py`：**PASS**（3,125 组选币测试、12 个偶数距离、71 个非星形接口、3,621 轮低层、3,520 轮余 2、3,240 轮非零校正、624 次大冲突与 2,272 次小冲突检查）。
- `python -B .\pst_round1_check.py`：**PASS**（全套原常数有理数不等式、$x_9=27,78$ 显式冲突交换、$d=2,3,4,5$ 小图精确有理谱插值）。
- `python -B .\pst_round2_check.py`：**PASS**（26 组任意构造的合法输入含 12 组超宽输入与 1 组非整数 $p$、$K=27$ 全套循环块、4 组显式读写验证的小矩阵接口、$d=2..6$ 精确符号特征投影与首次时刻间隔验证）。
- **依赖备注（轻微）**：`paper/figure.py`（源自 `round4/figure.py`）依赖 `reportlab` 库重绘矢量图；当前默认 Python 环境未安装 `reportlab`，终稿直接使用已生成的无损矢量 PDF `fibres.pdf`（SHA-256 `D574BEAC8DE9DB585C5E032677A95028058AB1AAB831D46B6C401C98BC3A4083`），已通过视觉核查确认与公式 (8) 的 $q=3,\ c=2$ 矩阵完全吻合。

### 3.4　文献引用、优先权与披露边界核查

截至 2026-12-23，逐条核对论文全部 7 篇文献：
- `[1]` Cançado, Coutinho, Spier, *Perfect state transfer at distance $d$ in graphs of quadratic order*, Hexagon 2612.02692v1 (2026-12-16) — 已核实，仍为 v1；Open Quantum Problems A35 仍将 $\pi/2$ 时刻二次规模列为未决后续问题。
- `[2]` 上述作者配套 Lean 仓库 `frederico-cancado/quadraticPST` 提交 `8f0e64b582368ae7b08c6829145a46536c97c645` — 已核对本地 `upstream/` 镜像 `HEAD` 完全一致，Apache 2.0 许可证与 `lean/NOTICE.md` 归属记录完整。
- `[3]` Christandl, Datta, Ekert, Landahl, *Phys. Rev. Lett.* 92 (2004), 187902 — 已核实。
- `[4]` Coutinho, Guo, *Special Matrices* 12 (2024), 20240025 (`doi:10.1515/spma-2024-0025`), Open Problem 2.2 — 已核实。
- `[5]` Godsil, *Discrete Mathematics* 312 (2012), 129–147 / `arXiv:1102.4898v3`, Lemma 4.2（笛卡尔积演化分解）— 已核实。
- `[6]` Kay, *The perfect state transfer graph limbo*, `arXiv:1808.00696v2` (2018) — 已核实。
- `[7]` B. Liu (Bowei Liu), *Polynomial-size graphs with perfect state transfer and graphs with rank-two average mixing*, Zenodo v1.0 (2026-12-09), `doi:10.5281/zenodo.24995075` — 已核实。

**明确边界与未声称事项**：
1. 形式化证明依赖经典选择公理（`Classical.choice`），给出存在性证明而非大常数显式图生成器。
2. 未声称以二次规模实现单位倍率商矩阵 $J_d$（原文第 7 节另一独立问题），亦未优化常数 $C_0, C$。
3. 论文第 7 节明确披露了初始方案来源、上游代码改写范围与生成式 AI 的深度参与，未声称已通过外部人类同行评审。优先权判断以 2026-12-23 可检索公开记录为限，对外投稿或公开发布前仍应按惯例进行最新一次文献查重与作者署名/致谢确认。

---

## 4　关键交付件清单与摘要

| 交付件 | 路径 | 说明 |
|---|---|---|
| 论文终稿 PDF（主交付） | [paper/main.pdf](paper/main.pdf) | 11 页，0 警告 / 0 Overfull，SHA-256: `ADBF4CD4AD27A07EE9378DFD460DFEF6EDD9AB9340689CF003EE45D89AD981EE` |
| 论文终稿源码 | [paper/main.tex](paper/main.tex) | 同步更新至 [round4/manuscript.tex](round4/manuscript.tex)，SHA-256: `B97ACCA36AD4D3A5D38E759C1ED2CD01FAB6B23A3B6D8176A45E584E0B50FFB5` |
| 论文矢量插图与脚本 | [paper/fibres.pdf](paper/fibres.pdf)、[paper/figure.py](paper/figure.py) | $q=3$ 内部循环块与端点星块示意图 |
| Round 4 同步 PDF 输出 | [round4/output/pdf/manuscript.pdf](round4/output/pdf/manuscript.pdf) | 与 `paper/main.pdf` 完全一致 |
| Lean 4 验证工程 | [lean/](lean/README.md) & [PST-Lean4-第三轮.zip](PST-Lean4-第三轮.zip) | 38 个核心文件哈希保持第三轮验收状态零改动 |
| 独立纯矩阵规约核验 | [round4/Specification.lean](round4/Specification.lean) | `Review.matrix_form` 等 5 项独立核查全部通过 |
| 项目总览与复现文档 | [README.md](README.md) | 顶层导航、主定理、定理-Lean 映射与复现指引 |
