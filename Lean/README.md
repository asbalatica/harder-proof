# Harder 一级同余的 Lean 形式化进度

[验收要求](AGENTS.md) · [领取与修复流程](QUEUE.txt) · [W 任务表](tasks/W.tsv) · [Z 任务表](tasks/Z.tsv) · [论文源码](harder-proof.txt) · [论文 PDF](../harder-proof.pdf)

本页记录 [PR #74 合并时的代码](https://github.com/asbalatica/harder-proof/tree/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean)。69 项任务中有 36 项达到队列的 `DONE` 条件。**主定理的 Lean 证明仍未完成。** 下文区分已经证明的推论、仍由调用者提供的数学前提和待修的接口。历史 PR 的说明以当时的版本为准。

## 接手前先查当前队列

从仓库根目录运行以下命令。用实际任务号替换 W25。

```sh
python Lean/setup.py --check
python Lean/queue.py check
python Lean/queue.py status
python Lean/queue.py graph W25
```

| #74 合并时的任务 | 下一步 |
| --- | --- |
| W25 可领取 | 核对 W18、W22、W24 的实际输出，目标是论文定理 10.6。 |
| W30、W32、W33 等待前驱 | W30 等 Z21，W32 等 Z36，W33 还缺 W25、W32、Z26、Z32。W33 要对同一见证证明 1.1 及 1.2。 |
| Z03 已有[草稿 #39](https://github.com/asbalatica/harder-proof/pull/39)，Z09 已领取 | Z03 的权一消失仍是 `KoszulWeightOneVanishing` 输入，须补支撑计算。接续已有分支前核对操作者，避免重复领取。 |
| Z10–Z15、Z21 可领取 | 按任务表中的归属和队列授权执行。需要代领时逐项确认已有授权。 |

### W25 的三个入口和交付目标

[定理 10.6](https://github.com/asbalatica/harder-proof/blob/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean/harder-proof.txt#L9128-L9228) 假设秩零 BSD 公式、$a$ 为奇数且 $M^{\mathrm{ss}}=1+\kappa(w)$。任务入口是 `Harder/Eisenstein/Odd.lean`。逐一确认以下结果适用于指定的格、扭转和系数环。

1. [W18](Harder/Det/WeightTwo.lean) 的 `deep_weightTwo_all_units` 给出深层权二坐标的单位性。须将乘积中的坐标识别为当前尖形式的坐标，保留全部本原扭转及嵌入。
2. [W22](Harder/Eisenstein/Lattice.lean) 的 `CommonPeriodData` 与 `critical_divisibility_rebase_iff_Lalg` 用于核对 $T_f$ 和整周期。换格时要抵消有限商的上同调长度和未扭 Betti 正部长度。
3. [W24](Harder/Eisenstein/Vertical.lean) 给出字符的秩计算。[`zeta_comparison_summary`](Harder/Eisenstein/Zeta.lean) 在比较数据下给出矩与剩余 ζ 映射的相容性。先在 $\kappa[[X]]$ 上比较行列式线，再在 $\kappa((X))$ 上比较元素，才能控制 $X=0$ 处的阶。

从权二的单位性得到权 $n$ 的乘积为单位后，还要证明各因子整，才能逐项推出指定坐标是单位。临界特化时保持同一格。令 $\mathcal D=(V_f^\vee/T_f^\vee)(-b)$ 和 $\mathcal D'=T_f(b+1)\otimes_{\mathcal O}(K_{\mathfrak P}/\mathcal O)$，W33 在合并分支时需要用到下面的长度等式，注意保留对偶不变量项。

$$
\operatorname{length}_{\mathcal O} H^1_f(\mathbb Q,\mathcal D)
-\operatorname{length}_{\mathcal O} H^0(\mathbb Q,\mathcal D')
=L_{\mathfrak p}.
$$

## W24 的符号修复与验收

[原审查 #61](https://github.com/asbalatica/harder-proof/pull/61#discussion_r5122882834) 指出了奇扭转分支的矛盾。[#66](https://github.com/asbalatica/harder-proof/pull/66) 引入上链复形、链映射、有限截断极限和 ζ 比较，但仍保留奇分支目标 $+1$。按[引理 10.4](https://github.com/asbalatica/harder-proof/blob/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean/harder-proof.txt#L9025-L9056)，当 $H^0$ 和 $H^2$ 消失时，$\chi=-\dim H^1$。原目标迫使维数为 $-1$。Lean 当时能从矛盾推出结论，但无法构造奇分支数据。

[#74](https://github.com/asbalatica/harder-proof/pull/74) 用扭转后字符的总指数 $e$ 定义奇偶性，并以 $\chi=((-1)^e-1)/2$ 计算目标。对 $i=2$ 和 $i=n$ 都适用。

| 对象 | 总指数 | 实共轭符号 | $\chi$ | $\dim H^1$ |
| --- | --- | --- | --- | --- |
| 由平凡字符扭转所得的字符 | $a_i=a+i-n$ | $-1$ | $-1$ | $1$ |
| 扭转后的边界字符 | $a_i-w$ | $+1$ | $0$ | $0$ |

- 构造 [`GlobalEulerRankData`](https://github.com/asbalatica/harder-proof/blob/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean/Harder/Eisenstein/Vertical.lean#L202-L257) 时给出 `twistedExponent`、有限性、零次和二次消失及 Euler 公式。`twistedOdd` 和 `eulerTarget` 由指数决定。`branch_and_boundary_ranks` 分别接收两个字符的数据。
- [`VerticalVanishingData`](https://github.com/asbalatica/harder-proof/blob/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean/Harder/Eisenstein/Vertical.lean#L407-L458) 用同一组权和分支标记记录两个指数。对两项边界微分 $d$，由核消失得单射，由余核有限维且秩零得满射。`vertical_boundary_vanishing` 现在返回 `Function.Bijective D.d`。
- [随模块编译的例子](https://github.com/asbalatica/harder-proof/blob/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean/Harder/Eisenstein/Vertical.lean#L463-L497) 在任意域上取一维奇字符项和恒等边界微分，同时构造两套数据。另核对了 $n=12$、$t=9$ 时的两个指数 $-7$ 和 $3$、对应的边界指数 $-18$ 和 $-8$，并验证 $\chi=+1$ 不可能。
- 全局 Euler 公式、上同调消失与有限截断分解仍是输入。环上的 `VerticalQuasiIsoData.quasiIso_H1` 仍需证明，不能仅凭域上的秩计算得到整拟同构。

在与合并版本文件一致的 [`bae8f00`](https://github.com/asbalatica/harder-proof/commit/bae8f009704e3ea179574d7cf7f3f221cb3fdabd) 上，用 Lean 4.34.1 和 [mathlib d13f23b7](lakefile.toml) 验证了环境，构建了 `Vertical`、`Zeta`，并完成全库 `lake build`（8979 项）。仅 `Upstream/GLn.lean` 有既有 linter 警告。对 W24 的 13 个声明执行 `#print axioms`，只见 `propext`、`Classical.choice`、`Quot.sound`。55 个 Lean 文件中，去掉注释和字符串后，未检出 `sorry`、`admit`、`axiom`、`opaque` 或 `unsafe`。这些检查不验证外部输入。

## 已合并的修复

### 量词、局部化与映射方向

以下两表覆盖 #60 至 #73 中 W24 以外的 12 项修复，共 13 个 Lean 文件。W24 的三个 PR 见上节。

| 任务和代码 | 修复内容 | 接续时检查 |
| --- | --- | --- |
| [Z02 · #60](https://github.com/asbalatica/harder-proof/pull/60) [剩余规范](Harder/Core/Conventions.lean) | 去掉把外块根固定为 $1,\omega^w$ 的条件。`outer_det_eq` 给出外块根之积，`det_compat` 比较中块行列式。`IsReducibleMiddle` 才指定可约中块的根。 | 按权 $a,b$ 取外块，分别记录 $T^\vee$ 和 $T^\vee(1)$。 |
| [W03 · #62](https://github.com/asbalatica/harder-proof/pull/62) [主定理见证](Harder/Core/Target.lean) | `AllPrimes` 和 `Away` 的量词显式要求 `ℓ.Prime`。`forget_all_primes_same_witness` 保留同一组见证。 | 固定 `spinL`，先取 $F,\mathfrak P$，再量化素数。只有 `Away` 加上 $\ell\ne p$。 |
| [W13 · #63](https://github.com/asbalatica/harder-proof/pull/63) [补齐 p 处同余](Harder/Transfer/AtP.lean) | 用单值算子、惯性作用和局部晶体多项式替代裸 `Prop` 字段。`complete_at_p_of_local_crystal` 在 $0<a<b<p-1$ 下把两个额外因子约化为一。 | 说明局部多项式如何与同一见证的 spin 因子和椭圆因子匹配，并检查素理想收缩。 |
| [W27 · #64](https://github.com/asbalatica/harder-proof/pull/64) [降层](Harder/Level/Remove.lean) | 具体化换位子、中心、菱形商和超特殊不变量。证明增广幂零，`level_removal_to_all_primes` 调用 W13。 | 该定理仍接收 `haway`。需要从降层所得的形式构造这个输入并验证是同一见证。 |
| [W17 · #65](https://github.com/asbalatica/harder-proof/pull/65) [垂直整性](Harder/Det/Integral.lean) | 由 $\mu=0$ 得 $\overline M\otimes_{\kappa[[X]]}\kappa((X))=0$，经导出约化的单射得到 $H^2_v/\mathfrak m_v H^2_v=0$。`VerticalResidualData.subsingleton` 在 $R_{(\varpi)}$ 上用 Nakayama。 | 核对单射及有限生成性。不能改为假设 $\overline M/X\overline M=0$。 |
| [W28 · #67](https://github.com/asbalatica/harder-proof/pull/67) [联合张满](Harder/Irred/RationalSpan.lean) | 修正 [#21](https://github.com/asbalatica/harder-proof/pull/21)、[#48](https://github.com/asbalatica/harder-proof/pull/48) 的旧方向。由紧像商群 $H^1(Q,V)=0$ 和五项正合列推出限制单射。`jointSpanFull_of_five_term` 用特征值分离和维数公式证明张满。 | 要提供两块的消失、嵌入、不同特征值和维数等式。不要沿用膨胀双射。 |
| [W29 · #68](https://github.com/asbalatica/harder-proof/pull/68) [混合 Selmer](Harder/Split/Rankin.lean) | 行列式比的指数为 $4$。`FineLevelTwist` 允许任意素数 $\ell\ge5$、$\ell\ne p$，证明 $\ell^2\ge25$ 且与 $p$ 互素。 | `lemma_8_1_mixed_selmer_vanishing` 仍把张满、局部关系和配对等式作为输入。检查最后的矛盾实际用到了哪些输入，见[待复核接口](#尚待复核的接口)。 |

### 用具体数学对象替换裸 `Prop` 字段

| 任务和代码 | 已实现的推论 | 仍需落实的输入 |
| --- | --- | --- |
| [W21 · #69](https://github.com/asbalatica/harder-proof/pull/69) [矩映射](Harder/Eisenstein/Moment.lean) | 在 [#52](https://github.com/asbalatica/harder-proof/pull/52) 的基础上，用 $p\mid a_p-1$ 推出普通性。用实际特征级数、置换、线性映射和核描述开与抛物特化。 | 从算术构造得到相应同余、类群和塔控制条件。重建 `Lattice`、`Even`、`Vertical`、`Zeta`。 |
| [W12 · #70](https://github.com/asbalatica/harder-proof/pull/70) [转移与包](Harder/Transfer/Packet.lean) | 分开双线性型符号、局部分裂与分歧。用分量群、极点阶和转移映射表示选取条件，用几乎处处的特征多项式等式比较附随表示。 | 核对基变换、包重数、全纯成员及与 Z04 的局部相容性。 |
| [W20 · #71](https://github.com/asbalatica/harder-proof/pull/71) [不可约分支](Harder/Det/IrredBK.lean) | 以惯性群上非平凡的行列式字符表示分歧。由层的二择一和导子条件推出 `level_is_prime` 与 `no_CM`。 | 将提升形式、导子和重数一输入落实到同一剩余商。 |
| [W26 · #72](https://github.com/asbalatica/harder-proof/pull/72) [泛性](Harder/Level/GenericPrime.lean)与[边界](Harder/Level/Boundary.lean) | 用 `NoForbiddenRatio` 和维数三约束消失范围。明确覆盖、互素、核与正规性，按层和 Hecke 映射陈述幂等元相容性。 | 证明泛性消失、边界控制与幂等元提升的输入，再给 W27 使用。 |
| [W31 · #73](https://github.com/asbalatica/harder-proof/pull/73) [普通尖族](Harder/Family/Ordinary.lean) | 使用有限生成、投射性、线性等价和收敛子列。`hecke_limit_true_eigenvector` 取最小幂零指数 $s$，从 $(\ker\chi)^{s-1}M$ 取出非零真特征向量。 | 核对极限模非零与幂零条件，区分 Iwahori 层和超特殊层的结论。 |

### 较早的修复如何影响当前接口

- [#12](https://github.com/asbalatica/harder-proof/pull/12) 调整了九个入口，涉及合成整环的素理想、三块表示、BSD 对偶扭结、Shapiro 塔、局部条件变更、圆分类群、Hecke 矩、限制映射和短格。接续时可查 `towerMap_comp`、`condQuot_exact` 和 `ModularPFinite`。其中剩余块和限制映射以后来的 #60、#67 为准。
- **W01、W11。** [#45](https://github.com/asbalatica/harder-proof/pull/45) 证明平坦局部基变换的长度缩放和分歧指数有限性。[#28](https://github.com/asbalatica/harder-proof/pull/28) 的 `detVal_lengthScaling` 把长度换算用于行列式赋值。
- **W03、W13。** [#19](https://github.com/asbalatica/harder-proof/pull/19)、[#20](https://github.com/asbalatica/harder-proof/pull/20)、[#25](https://github.com/asbalatica/harder-proof/pull/25) 把 spin 因子固定在存在量词之外，统一临界值与剩余特征，并由素理想收缩推出素性。
- **W04、W14、W18。** [#46](https://github.com/asbalatica/harder-proof/pull/46) 从空高度矩阵的行列式推出秩零调节子为一。[#44](https://github.com/asbalatica/harder-proof/pull/44) 显式使用无穷处指数条件。[#41](https://github.com/asbalatica/harder-proof/pull/41)、[#49](https://github.com/asbalatica/harder-proof/pull/49) 按深度量化全部本原扭转，并由楔的乘积分解证明 `total_eq_sum`、`coord_isUnit`。
- **W08、W19。** [#23](https://github.com/asbalatica/harder-proof/pull/23)、[#26](https://github.com/asbalatica/harder-proof/pull/26) 从逐核等变性构造 $U_p$ 的作用，处理标记核和 $m+1<p$。[#43](https://github.com/asbalatica/harder-proof/pull/43)、[#50](https://github.com/asbalatica/harder-proof/pull/50) 允许负指数，从整算子的 `factor_eq` 推出平滑因子的约化公式，接入 W16 的增广。
- **W09、W10。** [#22](https://github.com/asbalatica/harder-proof/pull/22)、[#30](https://github.com/asbalatica/harder-proof/pull/30) 处理 $p\nmid 2\cdot4\cdot m!$、投影分母及权反转。[#24](https://github.com/asbalatica/harder-proof/pull/24) 证明除以一致化元后两端分次仍固定，乘回可恢复原提升。原审查中的系数环和格问题另见下表。
- **W23、Z06。** [#53](https://github.com/asbalatica/harder-proof/pull/53) 定义正则化 Mellin 值和 `obstructionDim`，推出障碍维数为零时的条件性提升。[#55](https://github.com/asbalatica/harder-proof/pull/55) 证明短格函子复合保持全忠实性和正合性，从严格性和分次秩界构造 Artin 滤过数据。
- **Z05。** [#34](https://github.com/asbalatica/harder-proof/pull/34) 将 Chebotarev 用于有限商，显式处理上方素点换点的共轭和未分歧条件。核对 `quotientCondition_mk` 与 `frob_mem_of_conjClass` 的输入。

## 尚待复核的接口

修复已合并任务时，按[队列流程](QUEUE.txt)回到原分支。后续任务若依赖下列输入，应在 PR 中标明所用前提。

| 任务 | 现有问题 | 能验证修复的例子或推论 |
| --- | --- | --- |
| W09 · [原审查](https://github.com/asbalatica/harder-proof/pull/13#discussion_r5114513761) | [`image_filtration_eq_saturated`](https://github.com/asbalatica/harder-proof/blob/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean/Harder/Period/Integral.lean#L792-L804) 仍对整个有理空间 $V$ 要求 `IsNoetherian R V`，且饱和性遍历所有 $y\in V$。当一致化元在 $V$ 上可逆时，有限生成与 Nakayama 会迫使 $V=0$。 | 取非零格 $R\subset K$ 检验。[饱和性](https://github.com/asbalatica/harder-proof/pull/13#discussion_r5114513765) 只能在格内应用。$y=\varpi^{-1}$ 满足 $\varpi y\in R$，但 $y\notin R$。 |
| W10 · [原审查](https://github.com/asbalatica/harder-proof/pull/14#discussion_r5114691304) | [`CoefficientLongExact`](https://github.com/asbalatica/harder-proof/blob/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean/Harder/Selmer/Torsion.lean#L324-L364) 仍将整上同调和剩余上同调都设为 $k$ 向量空间。连接映射的核只描述系数提升。 | 整系数上同调及映射先在赋值环上构造，约化后再给出 $k$ 结构。另证局部 $p$ 处[有限条件](https://github.com/asbalatica/harder-proof/pull/14#discussion_r5114691307)与约化、短扩张相容。 |
| W29 · [最后一步](https://github.com/asbalatica/harder-proof/blob/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean/Harder/Split/Rankin.lean#L732-L748) | 保持定理签名不变，在临时副本中删去第 732–741 行的 10 条 `have _` 后仍编译通过。最后的矛盾用到了温和关系、行列式、交换子和给定的取值等式。 | 从 W06、W15、W28 及 Rankin 类构造实际取值关系，检查输入移除后哪一步失效。不要据此宣称已消去相关算术前提。 |

<details>
<summary>用 Lean 复核 W09 的零空间问题和 W10 的系数限制</summary>

在 `Lean/` 构建 `Harder.Period.Integral` 和 `Harder.Selmer.Torsion` 后，可用 `lake env lean --stdin` 检查以下两个推论。第二条说明在剩余特征 $p$ 下，每个 $k$ 向量空间都被 $p$ 消去，因而该结构无法表示一般的混合特征整上同调。

```lean
import Harder.Period.Integral
import Harder.Selmer.Torsion

-- W09 的现有条件迫使有理空间为零。
theorem noetherian_rational_ambient {R K V : Type*} [CommRing R] [IsLocalRing R]
    [Field K] [Algebra R K] [AddCommGroup V] [Module R V] [Module K V]
    [IsScalarTower R K V] [IsNoetherian R V]
    (ϖ : R) (hϖ : ϖ ∈ IsLocalRing.maximalIdeal R)
    (p : Kˣ) (hp : (p : K) = algebraMap R K ϖ) : Subsingleton V := by
  have hle : (⊤ : Submodule R V) ≤ IsLocalRing.maximalIdeal R • (⊤ : Submodule R V) := by
    intro x _
    let y := ((p : K)⁻¹) • x
    have hxy : ϖ • y = x := by
      rw [← IsScalarTower.algebraMap_smul K ϖ y, ← hp]
      exact smul_inv_smul₀ p.ne_zero x
    rw [← hxy]
    exact Submodule.smul_mem_smul hϖ (Submodule.mem_top : y ∈ (⊤ : Submodule R V))
  have ht : (⊤ : Submodule R V) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot
      (I := IsLocalRing.maximalIdeal R) (N := (⊤ : Submodule R V)) (IsNoetherian.noetherian _) hle
      (IsLocalRing.maximalIdeal_le_jacobson (⊥ : Ideal R))
  have hz (x : V) : x = 0 := by
    apply (Submodule.mem_bot R).mp
    rw [← ht]
    exact Submodule.mem_top
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

-- W10 的剩余域模条件迫使 p 消去整个模。
theorem residual_module_killed_by_p (k : Type*) [Field k] (p : ℕ) [CharP k p]
    {H : Type*} [AddCommGroup H] [Module k H] (x : H) : p • x = 0 := by
  rw [← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul]

#print axioms noetherian_rational_ambient
#print axioms residual_module_killed_by_p
```

</details>

### 剩余五个裸 `Prop` 字段

#74 消去了 W24 的 `twistedOdd : Prop`。以下五个字段仍可由调用者任意指定命题。这里仅统计形如 `field : Prop` 的字段，不包括有具体数学含义的证明字段，也不涵盖函数参数中可能隐藏的前提。

| 任务 | 字段 | 接续目标 |
| --- | --- | --- |
| W14 · [BettiInfinity](https://github.com/asbalatica/harder-proof/blob/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean/Harder/Det/BSDLine.lean#L232-L248) | `primitive_lagrangian` | 定义整格上的交替配对、各向同性与本原性，并证明负部投影指数为零。复查 W18 的调用。 |
| W23 · [StrictFiberData](https://github.com/asbalatica/harder-proof/blob/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean/Harder/Eisenstein/Even.lean#L570-L593) | `localSplit`、`shortLift` | 给出局部短正合列的截面和指定 $y$ 的短提升，说明障碍消失如何产生该提升。 |
| Z04 · [LocalFiniteData](https://github.com/asbalatica/harder-proof/blob/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean/Harder/Upstream/GLn.lean#L450-L452) 与 [AutomorphicRep](https://github.com/asbalatica/harder-proof/blob/2bfcd821738cf5d37ca96e5bfda53233a80e2f42/Lean/Harder/Upstream/GLn.lean#L610-L613) | `unr`、`cuspidal` | 对照上游定义局部未分歧性与尖性。保留惯性、单值和半稳定条件之间的区别，检查 W12、W27。 |

### 从上游声明到本地实例

- [OpenAI BSD](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI/AlgebraicGeometry/AbelianVariety/BirchSwinnertonDyer.lean#L15-L20) 对每个完备化选择给出 Sha 有限性。[W04](Harder/Upstream/BSD.lean) 用单个 `S` 和有限乘积。要识别具体 Sha 与秩、把 Tamagawa 乘积限制到有限支撑，并从 $B_0\times B_0^\vee$ 的对偶交换证明扭结阶相等。
- constantterm 的 [Compatibility](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L31992-L32019) 和 [Automorphy](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Challenge.lean#L33769-L33806) 要按实际 Galois 群和系数域实例化。[Z04](Harder/Upstream/GLn.lean) 的 `IsAutomorphic` 只保留 `series`。逐项核对局部限制、Hodge–Tate 权和单值算子各次幂的秩界。

以下是可检索的候选实现。表中版本来自对应提交的 `lean-toolchain`。跨版本移植先隔离验证，记录声明、缺失假设和转换证明，待在本项目固定版本中实际导入并复查依赖后再标为已接入。

| 固定源码 | Lean 版本 | 优先查找 |
| --- | --- | --- |
| [PaperLib](https://github.com/google-deepmind/formal-papers/tree/e40841e338ca701766205118b02a9f4339ceef94/PaperLib) | 4.36.0 | W07 的 Ferrero–Washington、Herbrand–Ribet，Z03 的 Koszul 与 Čech 比较 |
| [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/3bed7e37f3c504a99e8c07e9f309540812a7aa90) | 4.35.0-rc3 | W05、W06 的低次连续上同调和 Z05 的 Chebotarev |
| [AINTLIB](https://github.com/CBirkbeck/AINTLIB/tree/160e446617a2168c34c95bbe7a76c4105b392434) | 4.34.0-rc2 | W08、W09 的 Hecke 作用、模符号与复周期比较 |
| [ClassFieldTheory](https://github.com/n-yamaguchi-0729/ClassFieldTheory/tree/2eb22d6485af45f29c5219de6c49f196a61c4f49) | 4.34.0 | W07、W15、Z11 的射线类群和局部整体互反 |
