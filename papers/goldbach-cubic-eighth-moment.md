> **AI use statement.** This is a technical report produced by
> **DeepSeek Harness (model `deepseek-flash`)** working under the direction of the repository owner,
> together with external consultations of **GPT (OpenAI)**. The Lean development, the numerical
> certificates and the text were produced by DeepSeek Harness; GPT supplied two paper-level proofs
> that we then verified independently (the weighted second-moment bound `QDSumHyp` and the
> assembly that consumes it), and two counterexample theorems (the phase-selection construction
> showing that minor-arc pointwise bounds cannot be uniform in `A`, and the safe major-arc region).
>
> **Evidence discipline.** Only the seven statements in Table 1 of §2 are machine verified:
> each compiles under Lean 4.36.0 + Mathlib (`exit 0`, no `sorry`, no custom `axiom`; the kernel
> reports axioms `[propext, Classical.choice, Quot.sound]` only). Everything else is marked
> *paper* (a written argument, not kernel-checked) or *numerical* (finite enumeration) where it
> is stated. The GPT-supplied proof of `QDSumHyp` was additionally checked numerically before
> we relied on it (the identity `(1)` of that proof held in 576/576 exact-integer tests, and the
> two counting bounds it needs had zero violations over all tested families).
>
> **What is not claimed.** We have **not** proved the mother problem
> `E₄ ≪ M^ε |A|⁵`, and we have **not** proved the "blue team" lemma
> `E₄ ≪ M^ε(M^{7/8}|A|⁴ + |A|⁵)` claimed on the research desk. Both remain open; §4 states
> precisely where the gap is.
>
> **Licence.** This paper is released under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/),
> like the other papers in this directory. The Lean sources referenced below are part of the
> repository and carry its Apache-2.0 licence.


---

# 三次多项式八阶矩的和集精化与差层容错

### ——一份附 Lean 4 机器验证的技术报告（初稿 v2）

**证据分级约定.** 本文只有 **§2 表 1 中的七项**是机器验证的（Lean 4.36.0 + Mathlib，`exit 0`、无 `sorry`、无自定义 `axiom`、内核报告的公理仅为 `[propext, Classical.choice, Quot.sound]`）。凡未列入表 1 的陈述，一律为**纸面**（paper，人写的严格论证，未经内核检查）或**数值**（有限枚举），文中逐处标注。**我们没有解决母题，也没有解决所谓"蓝队引理"；两者仍然开放。**

---

## 摘要

设 $P\in\mathbb Z[x]$，$\deg P=3$，$A\subseteq[1,M]$ 为任意子集，$n=|A|$，记

$$
E_4(P,A):=\int_0^1\Big|\sum_{a\in A}e(\alpha P(a))\Big|^8\mathrm d\alpha
=\#\big\{(x,y)\in A^4\times A^4:\ \textstyle\sum_i P(x_i)=\sum_j P(y_j)\big\},
$$

其中 $e(t)=e^{2\pi it}$。本报告的核心是一条**和集精化**：

$$
E_4(P,A)\ \le\ C_{P,\varepsilon}\,M^{\varepsilon}\,n^4\,|A+A| .\tag{A1}
$$

它在 $|A+A|\le 2M-1$ 上把 Hughes–Wooley 定理 4.1 的 (4.2)（即 $M^{1+\varepsilon}n^4$）收回到平凡因子，因而**严格强于 (4.2)**（A1 蕴含 (4.2)，反之不成立）。围绕它我们得到：固定基数的平均定理（$\asymp n^4+n^8/M^3$）、三次加性能量 $E_3\ll_{P,\eta}M^\eta n^2$、漏层的四阶界 $HEst$、与 $U$ 无关的加权求和界 $QDSumHyp$，以及一条**完全无条件**的差层容错定理 $E_4\ll M^\varepsilon\big((1+|U|)n^4+d_U^3\big)$。此外还有十二条覆盖族、三条反例族与十一条判死清单。母题 $E_4\ll M^\varepsilon n^5$ 仍未被证明，也未被否证。

---

## 1 引言

### 1.1 问题

对 $\alpha\in[0,1]$ 令 $S_{P,A}(\alpha)=\sum_{a\in A}e(\alpha P(a))$。$E_4$ 是 $S_{P,A}$ 的 $L^8$ 范数的八次方；展开平方后，积分把相位正交化，故 $E_4$ 恰是上式中"四项 $P$-和相等"的八元组个数（只需**一个**方程，因为只有一个相位变量 $\alpha$）。把 $A$ 取成完整区间 $[1,M]$ 时 $E_4\asymp M^5$（Hua 型上界 + 鸽笼下界，本文经 [1] 的 [13] 即 Vaughan 1986 转引，未核原文）。

**母题（未解）.** 是否存在 $C_{P,\varepsilon}$ 使
$$
E_4(P,A)\ \le\ C_{P,\varepsilon}M^{\varepsilon}n^5\qquad(\forall A\subseteq[1,M])\tag{M}
$$
即"把 $2M$ 的平凡因子换成 $n$"。这是任意子集上的离散限制问题；对完整区间它已由 Hua 型论证给出（$M^\varepsilon n^5$ 在 $n\asymp M$ 处与 $E_4\asymp M^5$ 同阶，故指数不能改进）。

### 1.2 已知最好的界

Hughes–Wooley [1, Theorem 4.1] 证明：对任意整系数 $\phi$、$\deg\phi=k\ge3$、任意有限支撑复系数 $a$，

$$
\|\mathrm Ea\|_{L^4(\mathbb T)}^4\le C_\varepsilon N^{\varepsilon}\|a\|_{\ell^2}^4,\tag{4.1}
$$
$$
\|\mathrm Ea\|_{L^8(\mathbb T)}^8\le C_\varepsilon N^{1+\varepsilon}\|a\|_{\ell^2}^8.\tag{4.2}
$$

取 $a=\mathbf 1_A$、$N=M$ 得 $\|a\|_{\ell^2}^4=n^4$，故 (4.2) 即 $E_4\le C_\varepsilon M^{1+\varepsilon}n^4$。其证明第 3 步把差 $h=x_1-y_1+x_2-y_2\in[-4N,4N]$ 线性分层（约 $8N+1$ 层），第 4 步用 Parseval 平凡界 $\sum_l c_2'(l)\le A^4$ 吞掉整条 $l$-和——**这一步就是 $M^{1+\varepsilon}$ 的来源，也是 $|A+A|$ 可以插进去的位置**。原文全文没有出现 sumset / doubling / $|A+A|$ 等任何加性结构（对本地全文 [1] 的 894 行做过关键词检索，零命中）。

同一方向上的先行者只覆盖特殊集合：Anderson–Hu–Liu–Talmage [4] 对 ellipsephic 集在 $|A+A|\le K|A|$（"small digit sumsets"）下改进 H–W 的矩估计，但做的是 $(x,x^3)$ 的**十阶**矩且 $(K,\text{digital})$ 假设不可去；Biggs [5] 把"和集小 $\Rightarrow$ 线性方程解少"塞进 efficient congruencing（二次情形）。同一时期 Lai–Wu [2] 走的是另一条路（见 §1.4）。

与 [4][5] 的机制差别值得单独一句：它们把"和集小"当作**假设**（$|A+A|\le K|A|$，$K$ 固定），从而在给定 $K$ 下改进指数；我们不做任何假设，而是把 $|A+A|$ **留作显式参数**。代价是：只有当 $|A+A|$ 事实上小于 $M$ 时才有增益。两种写法的信息量不同——[4][5] 的结论对 $K$ 依赖不可分离，而 (A1) 在 $|A+A|$ 与 $M$ 同阶时自动退化到 (4.2)，这使它可以被后续工作直接当作"带结构因子的 (4.2)"引用。

### 1.3 本报告的主结果

**(A1)** 把 (4.2) 的第 3 步"线性分层"换成"落在 $A+A$ 里的分层"，得到 $M^\varepsilon n^4|A+A|$。因为 $|A+A|\le 2M-1$，A1 立刻给出 (4.2)（差常数 2）；反之不成立：当 $|A+A|\asymp n\ll M$ 时 A1 给 $n^5$，而 (4.2) 只给 $M^{1+\varepsilon}n^4$，相差 $M/n$ 的因子。所以

$$
\text{(A1)}\ \Longrightarrow\ \text{(4.2)},\qquad \text{(4.2)}\ \not\Longrightarrow\ \text{(A1)} .
$$

**必须同时说清 A1 的增益边界**：A1 相对 (4.2) 的改进量恰是因子 $M/|A+A|$；在稠密集（$n\asymp M$）上 $|A+A|\asymp M$，两者**重合**，A1 没有任何增益。A1 的严格增益区间是 $|A+A|\ll M$（更精确地 $|A+A|\le M^{1-\delta}$ 给 $M^{1-\delta+\varepsilon}n^4$）。

### 1.4 与 Lai–Wu 的划界（互不蕴含）

Lai–Wu [2] 证明的是**两变量**八阶矩

$$
\int_{[0,1]^2}\Big|\sum_{n\le N}b_ne(nx+n^3y)\Big|^8\mathrm dx\,\mathrm dy\ll_\varepsilon N^{1/2-1/47500+\varepsilon}\Big(\sum_{n\le N}|b_n|^2\Big)^4 ,
$$

它计的是**两个方程**（$\sum x_i=\sum y_i$ 且 $\sum x_i^3=\sum y_i^3$）的八元组；我们的 $E_4$ 只有**一个**方程。因此

$$
\mathrm{LW}(A)\ \le\ E_4(P,A),
$$

即"子集计数"的上界推不出超集计数的上界；**两者互不蕴含**。量级上：在完整区间上 $E_4=N^{5+o(1)}$，而 [2] 的界是 $N^{4.49998+o(1)}$——归一化差 $N^{1/2}$，属不同对象，不可直接比较。这一点在写作与引用中必须声明，否则会读成"我们改进了 Lai–Wu"。

### 1.5 外部动机与其局限

Althöfer–Chen–Perelli–Pintz [6, Theorem F] 直接把 (4.2) 当作输入：其 (4.4) 形如 $(\int|K|^q)^{1/q}\ll N^{b/q+\varepsilon}Z^{1/2}$，[6] 取 $q=8,b=1$（即 (4.2)），并由此得到 $\alpha_k=(k+2b)/q$，故 $\alpha_3=5/8$。这说明**子集侧八阶矩的 $M$ 指数越干净，Goldbach 型例外集指数越好**。但必须诚实指出两点：(i) A1 与 (4.2) 在 $|A|\asymp M$ 处重合，而 [6] 的例外集 $A$ 没有任何结构假设，所以 **A1 本身不能直接改进 $\alpha_3$**；(ii) 能改进 $\alpha_3$ 的是"把 (4.2) 的 $N^1$ 降到 $N^{1-\delta}$（对**任意** $A$）"，而这正是本文**没有**做到的（见 §4.2 的蓝队引理与精确障碍）。

---

## 2 主结果（全部标注 Lean 4.36 机器验证）

下表七项各自的交付文件都由单一 `import Mathlib` 自包含（一项可能含多个文件，见表）；每份文件均以 `lake env lean <绝对路径>` 编译通过并返回 0，`#print axioms` 逐条报告 `[propext, Classical.choice, Quot.sound]`。

**表 1（机器验证清单）**

| # | 定理 | 文件（相对 `work-goldbach/v3/`） | 行数 | Lean 主定理名 |
|---|---|---|---|---|
| 1 | **A1**：$E_4\le CM^\varepsilon n^4\lvert A+A\rvert$（**严格强于 (4.2)**） | `divbound/E4Final.lean` | 2,381 | `E4_le_card_add_mul` |
| 2 | **B1 平均版**：$\mathbb E_{A\in\binom{[M]}{n}}E_4\le C_{P,\varepsilon}M^\varepsilon(n^4+n^8/M^3)$，**下界同阶** | `b1bridge/B1W3Bridge.lean` + `b1/B1_Lower.lean` | 2,703 + 661 | `B1_upper_of_A1_true` / `B1_lower` |
| 3 | **$E_3\ll_PM^\eta n^2$**（三次加性能量） | `e3/E3Main.lean` | 2,564 | `E3_le_rpow` |
| 4 | **$HEst$**：$\int\|H\|^4\ll M^\eta(n^4+d_U^3)$（无条件） | `difflayer3/DL6_HEst.lean` | 2,286 | `HEst_proved` |
| 5 | **加权矩恒等式**（`prod_moment` 等 4 条）+ `abs_mu_le` | `b1w2/B1W2_{Mu,Mean,Expand8,Assemble}.lean` | 4,569 | `prod_moment`, `abs_mu_le` |
| 6 | **$QDSumHyp$**：$\sum_{s\in U}\int\|H_s\|^2\|K\|^4\ll M^\eta n^4$，**常数与 $U$ 无关** | `qdsum6/QDSum6.lean` | 1,797 | `QDSumHyp_final` |
| 7 | **定理 (1)**：$E_4\ll M^\varepsilon\big((1+\lvert U\rvert)n^4+d_U^3\big)$，**完全无条件** | `thm1b/Thm1Uncond.lean` | **6,871** | `E4_le_of_diffLayer_unconditional` |

七项合计 **23,171 行**（各文件为自包含单体，后项逐字含前项内容，故存在重复计数；行数口径与两处更正见 §6.3）。

**七项之间的依赖关系**（阅读顺序建议）：定理 1 是源头（只有它需要三次多项式的代数刚性）；定理 2 的上界用它、下界独立；定理 3 与定理 1 共用同一套"三因子 + 除数"机器（`E4Final.lean` §11 的 `Dcard_zero_le_rpow` 同时是两者的输入）；定理 4（$HEst$）与定理 5（矩恒等式）互不依赖；定理 6 以定理 3 为参数；定理 7 以定理 3、4、6 为零件，并在文件内用 `E3Bridge` 把定理 3 接进来。因此"定理 7 无条件"这句话的准确含义是：**它所在的单一文件里，所有上游引理都被内核重新检查，签名中不再残留任何能量假设**。

### 定理 1（A1：有界倍增八阶矩界）

**陈述.** 对任意 $P\in\mathbb Z[x]$、$\deg P=3$、任意 $\varepsilon>0$，存在 $C=C(P,\varepsilon)>0$，使对一切 $M\ge2$ 与一切 $A\subseteq[1,M]$，

$$
E_4(P,A)=\#\{(x,y)\in A^4\times A^4:\textstyle\sum P(x_i)=\sum P(y_j)\}\ \le\ C\,M^{\varepsilon}\,|A|^4\,|A+A| .
$$

**逐字 Lean 陈述**（`divbound/E4Final.lean:2332`）:

```lean
theorem E4_le_card_add_mul (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      ((E4set P A).card : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 * ((A + A).card : ℝ)
```

机器验证：**是**（无条件，公共假设 `natDegree = 3` 即为题面前件）。Lean 里 $E_4$ 以碰撞集 `E4set` 的基数出现，它与积分定义的等价性由 `E4_eq_card` 给出（`∫₀¹‖S‖⁸ = #E4set`，在 `b1/B1_Integral.lean` 与本文件中由核检查）。附带机器验证的推论 `mother_of_small_doubling`：$|A+A|\le M^{\varepsilon/2}n\Rightarrow \#\mathrm{MSet}(P,M,A)\le CM^\varepsilon n^5$。

### 定理 2（B1：固定基数平均，上界与下界同阶）

记 $C([M],n)=\{A\subseteq[1,M]:|A|=n\}$，

$$
\mathbb E_{A\in C([M],n)}E_4(P,A):=\frac{1}{\binom Mn}\sum_{A\in C([M],n)}E_4(P,A).
$$

**陈述.** 存在 $c=c(P)>0$ 与 $C=C(P,\varepsilon)>0$，使对一切 $M\ge2$、$1\le n\le M$，

$$
c\Big(n^4+\frac{n^8}{M^3}\Big)\ \le\ \mathbb E_{A\in C([M],n)}E_4(P,A)\ \le\ C\,M^{\varepsilon}\Big(n^4+\frac{n^8}{M^3}\Big).
$$

**逐字 Lean 陈述**（上界 `b1bridge/B1W3Bridge.lean:2640`；下界 `b1/B1_Lower.lean:533`）:

```lean
theorem B1_upper_of_A1_true (P : Polynomial ℤ) (hA1hyp : A1Hyp (E4 P)) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      ∀ n : ℕ, 1 ≤ n → n ≤ M →
        B1trueAvg P M n
          ≤ C * (M : ℝ) ^ ε * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3)

theorem B1_lower (P : Polynomial ℤ) (hdeg : P.natDegree = 3) (M n : ℕ)
    (hM : 2 ≤ M) (hnM : n ≤ M) :
    ∃ c : ℝ, 0 < c ∧
      c * ((n : ℝ) ^ 4 + (n : ℝ) ^ 8 / (M : ℝ) ^ 3) ≤ B1avg P M n
```

其中 `B1trueAvg P M n = (∑ A ∈ (Icc 1 M).powersetCard n, E4 P A) / (M.choose n)`、`B1avg` 同式；`A1Hyp` 是 A1 在 $A=[1,M]$ 上的特化。

机器验证：**上界为条件陈述**——Lean 里它带显式假设 `A1Hyp (E4 P)`，因为本仓库的编译方式（逐文件 `lake env lean`、单文件 `import Mathlib`、不支持跨目录 `import`）无法把定理 1 直接接线进来；而 `A1Hyp` 正是定理 1 的推论（取 $|A|=M$、$|A+A|\le2M-1$）。**下界无条件。** 因此"B1 上界"在数学上无条件，在 Lean 中是"A1 $\Rightarrow$ B1"这一条件式，本文按后者标注。

**推论（平均意义下的母题，纸面一行）.** 因 $n\le M$ 时 $n^8/M^3\le n^5$，故 $M^\varepsilon(n^4+n^8/M^3)\ll M^\varepsilon n^5$；即**在固定基数的平均意义下母题成立**。这**不是**母题本身：平均界不能排除稀疏的坏集（例外比例见 §3.2）。

### 定理 3（三次加性能量）

**陈述.** 对任意 $P\in\mathbb Z[x]$、$\deg P=3$、任意 $\eta>0$，存在 $C=C(P,\eta)>0$，使 $M\ge2$、$A\subseteq[1,M]$ 时

$$
E_3(P,A):=\#\{(a,b,c,d)\in A^4:\ P(a)+P(b)=P(c)+P(d)\}\ \le\ C\,M^{\eta}\,|A|^2 .
$$

**逐字 Lean 陈述**（`e3/E3Main.lean:2536`）:

```lean
theorem E3_le_rpow (P : Polynomial ℤ) (hdeg : P.natDegree = 3) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M →
      (E3 P A : ℝ) ≤ C * (M : ℝ) ^ η * (A.card : ℝ) ^ 2
```

另有外形逐字版 `E3_le_rpow_forall`（`∀ η > 0, ∃ C, …`）同文件机器验证。**注意区分对象**：$E_3$ 是"$A^4$ 上单方程碰撞数"（量级不超过 $n^4$），与二维三重能量 $J_3$（两变量、[3]）不是同一个量，不可互相代入；$E_3$ 也不是"平方和能量" $E_2(P,A)=\#\{(a,b)\in A^2:P(a)=P(b)\}$——后者由零纤维界 `subPDiff_zero_fiber_card_le` 直接给出 $E_2\le3|A|$，量级完全不同。

### 定理 4（$HEst$：漏层四阶界）

**陈述.** 对任意 $\deg P=3$、任意 $\eta>0$ 存在 $C=C(P,\eta)$，使 $M\ge2$、$A\subseteq[1,M]$、任意 $U\subseteq\mathbb Z$ 都有

$$
\int_0^1\|H_{P,A,U}(t)\|^4\,\mathrm dt\ \le\ C\,M^{\eta}\big(|A|^4+d_U(A)^3\big),\qquad d_U(A):=\#\{(a_1,a_2)\in A^2:a_1-a_2\notin U\}.
$$

**逐字 Lean 陈述**（`difflayer3/DL6_HEst.lean:2261`；定义在同文件 `:759`）:

```lean
def H4Hyp (P : Polynomial ℤ) : Prop :=
  ∀ (η : ℝ), 0 < η → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M →
    ∀ (A : Finset ℕ), A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
      (∫ t in (0 : ℝ)..1, ‖Hpart P A U t‖ ^ 4)
        ≤ C * (M : ℝ) ^ η * (((A.card : ℝ) ^ 4) + ((dU A U : ℝ) ^ 3))

theorem HEst_proved (P : Polynomial ℤ) (hdeg : P.natDegree = 3) : HEst P
```

机器验证：**是**，无条件。$d_U$ 的语义是"落在给定差集 $U$ 之外的有序差对个数"（Lean 定义 `:2143`：`((A ×ˢ A).filter (fun p => diffMap p ∉ U)).card`）。

### 定理 5（加权矩恒等式与 $|\mu_8|$ 界）

设 $S$ 为底集、$p+q=1$、$w_p(B)=p^{|B|}q^{|S|-|B|}$、$\xi_x(B)=\mathbf 1_{x\in B}-p$。以下四条为**恒等式**（不是不等式）：

1. 归一：$\sum_{B\subseteq S}w_p(B)=1$；
2. 零均值：$x\in S\Rightarrow\sum_B w_p(B)\xi_x(B)=0$；
3. 二阶矩：$x\in S\Rightarrow\sum_B w_p(B)\xi_x(B)^2=pq$；
4. 独立性：若 $T\subseteq S$ 上某 $x$ 的重数为 $1$，则 $\sum_B w_p(B)\prod_{y\in T}\xi_y(B)^{m(y)}=0$。

一般形式与八元组版本（逐字，`b1w2/B1W2_Mean.lean:208, 674`）:

```lean
theorem prod_moment (p q : ℝ) (hpq : p + q = 1) :
    ∀ (T : Finset ℕ) (S : Finset ℕ), T ⊆ S → ∀ m : ℕ → ℕ,
      ∑ B ∈ S.powerset, wgt p q S.card B * ∏ x ∈ T, xi p x B ^ (m x)
        = (p + q) ^ (S.card - T.card) * ∏ x ∈ T, (q * (-p) ^ (m x) + p * q ^ (m x))

theorem abs_mu_le {p q : ℝ} (hpq : p + q = 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {S : Finset ℕ} {c : Fin 8 → ℕ} (hc : ∀ i, c i ∈ S) :
    |mu8 p q S c| ≤ p ^ (rngOf c).card
```

机器验证：**是**，无条件。`abs_mu_le` 是 B1 上界中"中心化抽样"一步的定量核心：只有"每个用到的点重数 $\ge2$"的项存活，且存活项被 $p^{\#\{\text{用到的点}\}}$ 控制。

### 定理 6（$QDSumHyp$：与 $U$ 无关的加权求和界）

**陈述.** 设 $\deg P=3$。若 $E_3\ll_PM^\eta n^2$（定理 3），则对任意 $\eta>0$ 存在 $C=C(P,\eta)$，使一切 $M\ge2$、$A\subseteq[1,M]$、**任意** $U\subseteq\mathbb Z$ 都有

$$
\sum_{s\in U}\int_0^1\|H_{P,A,s}(t)\|^2\,\|S_{P,A}(t)\|^4\,\mathrm dt\ \le\ C\,M^{\eta}\,|A|^4 ,
$$

其中 $H_{P,A,s}$ 是差层分解中按差 $s$ 切出的那一层（Lean 名 `Hlayer`）。

**逐字 Lean 陈述**（`qdsum6/QDSum6.lean:1759`）:

```lean
theorem QDSumHyp_final {P : Polynomial ℤ}
    (E3Hyp : ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
        A ⊆ Finset.Icc 1 M → ((E3 P A : ℝ) ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 2)))
    (hdeg : P.natDegree = 3) :
    ∀ (η : ℝ), 0 < η → ∃ C, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
      A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
        (∑ s ∈ U, ∫ t in (0 : ℝ)..1, ‖Hlayer P A s t‖ ^ 2 * ‖Ssum P A t‖ ^ 4)
          ≤ C * (M : ℝ) ^ η * ((A.card : ℝ) ^ 4)
```

机器验证：**是**（以定理 3 为参数；该参数在定理 7 所在的 `Thm1Uncond.lean` 中由 `E3Bridge.E3Hyp_of_E4Doubling` 显式消去）。**关键点**：右端与 $U$ 的大小**无关**——这正是差层分解可以不付 $|U|$ 代价的原因。

### 定理 7（定理 (1)：差层容错，完全无条件）

**陈述.** 对任意 $\deg P=3$、任意 $\varepsilon>0$ 存在 $C=C(P,\varepsilon)>0$，使一切 $M\ge2$、$A\subseteq[1,M]$、**任意** $U\subseteq\mathbb Z$ 都有

$$
E_4(P,A)\ \le\ C\,M^{\varepsilon}\Big(\big(1+|U|\big)|A|^4+d_U(A)^3\Big).\tag{1}
$$

**逐字 Lean 陈述**（`thm1b/Thm1Uncond.lean:6855`）:

```lean
theorem E4_le_of_diffLayer_unconditional (P : Polynomial ℤ) (hdeg : P.natDegree = 3) :
    ∀ (ε : ℝ), 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ), 2 ≤ M → ∀ (A : Finset ℕ),
      A ⊆ Finset.Icc 1 M → ∀ (U : Finset ℤ),
        ((_root_.B1.E4set P A).card : ℝ)
          ≤ C * (M : ℝ) ^ ε
              * ((1 + (U.card : ℝ)) * ((A.card : ℝ) ^ 4) + ((_root_.DiffLayer.dU A U : ℝ) ^ 3))
```

机器验证：**是**，且签名里**只剩 $P$ 与 $\deg P=3$**（`E3Hyp` 已被消去；`#print axioms` 报 `[propext, Classical.choice, Quot.sound]`，无 `sorryAx`）。取 $U\supseteq A-A$ 使 $d_U=0$ 即回到定理 1 的差集版本；取 $U$ 为 $A-A$ 的一个小切片即得覆盖族⑨（§4）。**它的局限写在 §4.2，不可忽略。**

---

## 3 证明思路（每定理 1–2 段，指向 Lean 文件）

### 3.1 定理 1：把"线性分层"换成"和集分层"

第一步是**层上柯西**：把八元组按"前一对的和"$\lambda=x_1+x_2$ 分组，同一 $\lambda$ 层用 Cauchy–Schwarz，得 $E_4\le|A+A|\cdot Z$，其中 $Z=\sum_\ell q(\ell)D(-\ell)$、$q(\ell)$ 是"坐标和相等且 $P$-差分为 $\ell$"的四元组个数、$D(\ell)$ 是"$P$-差分和等于 $\ell$"的四元组个数（Lean：`E4set_card_le_card_add_mul_Zsum`、`Zset_card_eq_sum_QD`）。这一步就是 $|A+A|$ 进入的**唯一**位置；它替代了 H–W 的 $8N+1$ 层。

第二步是**三因子刚性**：$P(x_1)-P(y_1)+P(x_2)-P(y_2)+P(x_3)-P(y_3)=P(x_4)-P(y_4)$ 在 $\deg P=3$ 时经差分因式分解迫使 $\ell=-(3c_3s+2c_2)(a-c)(b-c)$，于是 $\ell\ne0$ 时 $q(\ell)\le(2\tau(|\ell|))^2$（`Qcard_le_divisors`），$\ell=0$ 时 $q(0)\le3n^2$（`Qcard_zero_le`），而 $D(0)=E_3\ll M^\delta n^2$（`Dcard_zero_le_rpow`；这正是定理 3，也是两者共用机器的原因）。配合自证的 $\tau(m)\le C_\delta m^\delta$（`card_divisors_le_rpow`，252 行独立件 `L1_Tau.lean`）与 $\sum_\ell D(\ell)=n^4$，得 $Z\ll M^{\varepsilon}n^4$，装配为 `divBound_unconditional` 与 `E4_le_card_add_mul`。中间件：`divbound/E4Cauchy.lean`（1,158 行）。**这一步的代价必须说清**：$q(0)\le3n^2$ 与 $D(0)\ll M^\delta n^2$ 是"$\ell=0$ 例外"——若不把零层单独拆出（$\tau(0)=0$，$D(0)$ 不受 $\tau$ 界控制），会得到错误的 $n^6$ 量级。这是纸面草稿里真实出现过的错误，Lean 版本把它修掉了。（工作笔记此处把 $D(0)$ 记成 $E_2$；按 Lean 定义 `Dcard 0 = E_3`（`E3_eq_Dcard_zero`），本文按 Lean 口径写。）

### 3.2 定理 2：下界、中心化抽样、回到恰 $n$ 元

设 $S=[1,M]$、$p=2n/M$（截断到 $\le1$）。**上界**分三步：(i) 把 $E_4$ 化为碰撞计数并对底集固定版本换序，得 $\mathbb E=\sum_{j=0}^{8}N_j\rho_j$，$N_j$ 是"支撑恰 $j$ 个点的碰撞对"个数、$\rho_j=\prod_{i<j}(n-i)/(M-i)$（`B1trueAvg_eq`）；(ii) 加权侧同一组 $N_j$ 展开为 $\sum_jN_jp^j$（`B1avg_eq_card`），逐项 $\rho_j\le p^j$ 得**纯 $\le$、常数 1** 的桥 $B1trueAvg\le B1avg$（`B1trueAvg_le_B1avg`，仅需 $M\ge14$）；(iii) 加权侧用中心化抽样：$T\xi$ 的八阶矩 $\le4\cdot8^8m^4$（$m=pM$），均值项用定理 1（在 $S$ 上 $|S+S|\le2M$），存活项用定理 5 的 `abs_mu_le`。$M\le13$ 的小档用 $\mathbb E\le M^8\le13^8$ 独立吃掉。**下界**：对角八元组 + 值域 Cauchy 给出 $c_P(n^4+n^8/M^3)$，无条件（`B1_lower`）。

例外比例（纸面，MEMO §B1）：$\#\{A:E_4>M^\delta n^5\}/\binom Mn\ll M^{-\delta}/n+M^{-\delta/2}(n/M)^3$——即坏集可以存在，只是稀疏；这正是"平均界推不出母题"的定量形态。

### 3.3 定理 3：和纤维 = 差纤维（反射不变性）

$E_3=\sum_\lambda r_2(\lambda)^2$ 是"和"纤维平方和，而二元差纤维 $D_{\mathrm{pair}}(\lambda)=\#\{(a,b)\in A^2:P(a)-P(b)=\lambda\}$（Lean 名 `Dpair`）完全是另一个对象。逐个纤维**不相等**（例：$P=x^3$、$A=\{1,2\}$ 时 $r_2(9)=2$ 而 $D_{\mathrm{pair}}(7)=1$），但**平方和相等**（Lean：`E3_eq_sum_Dpair_sq`），理由是加性能量在反射 $b\mapsto-b$ 下不变，显式双射 $(a,b,c,d)\mapsto(a,d,c,b)$。于是 $E_3=\sum_\lambda D_{\mathrm{pair}}(\lambda)^2\le\big(\max_\lambda D_{\mathrm{pair}}(\lambda)\big)\cdot\sum_\lambda D_{\mathrm{pair}}(\lambda)=\big(\max_\lambda D_{\mathrm{pair}}(\lambda)\big)\cdot n^2$。两档处理：$\lambda=0$ 层用 $D_{\mathrm{pair}}(0)\le3n$（`subPDiff_zero_fiber_card_le`：$a=b$ 的 $n$ 个解，加二次因子每点至多两个非对角解）；$\lambda\ne0$ 层用**三因子除数界** $D_{\mathrm{pair}}(\lambda)\le4\tau(|\lambda|)$（`subPDiff_fiber_card_le` 给 $2\cdot\#\mathrm{intDivisors}(\lambda)$，再用 `card_intDivisors_le` 换成 $4\tau$）。配合 $\tau(m)\le C_\eta m^\eta$ 与 $|\lambda|\le CM^3$，得 $\ll M^\eta n^2$（`E3_le_rpow`）。**易错点**：若把 $\lambda=0$ 混进 $\max_\lambda D_{\mathrm{pair}}(\lambda)$，会得到 $3n\cdot n^2$ 的错误量级；$\tau(0)=0$ 也说明"$\lambda=0$ 用 $\tau$ 界"是原则上错的。（另有一个四变量的碰撞量 `Dcard`，满足 $E_3=\texttt{Dcard}(0)$，其界 `Dcard_zero_le_rpow` 与定理 1 共用；`E3Main.lean` 的**形式化实际走的就是这条 `Dcard` 路线**，上面用 `Dpair` 的叙述是等价的纸面版本。）

### 3.4 定理 4–6：差层分解的三块

把差对按"$a_1-a_2\in U$"切成**保留层**与**泄漏层**。保留层的代价是 $(1+|U|)n^4$——把差约束到 $U\cup\{0\}$ 后，组合计数给出这一量级；泄漏层用二阶矩 $HEst$（定理 4）控制，交叉项由 $QDSumHyp$（定理 6）控制，而定理 6 的关键是**常数与 $U$ 无关**——因为 $q_U(\ell)$ 的 $\ell\ne0$ 部分由三因子除数界统一压到 $4\tau(|\ell|)^2$，$U$ 只决定求和范围。三者拼出定理 7。文件：`difflayer5/DL1–DL5`（层 1–5）、`difflayer3/DL6_HEst.lean`、`qdsum6/QDSum6.lean`、`thm1b/Thm1Uncond.lean`。

### 3.5 定理 5 与大 $U$ 的界面

`prod_moment` 是"逐点独立"的代数恒等式：把 $T$ 逐点插入归纳，每插入一点乘上 $(q(-p)^{m}+pq^{m})$ 并对剩余点保持 $(p+q)^{\#\text{余}}$。由此 $m(x)=1$ 时右端为零（零均值/独立性），$m(x)=2$ 时给出 $pq$。`abs_mu_le` 把"$|\mu_8|\le p^{\#\text{用到的点}}$"落到 $j\le4$ 的存活项上，从而 $\sum|\mu_8|\le8^8\sum_j(pM)^j\le4\cdot8^8m^4$。

---

## 4 覆盖与边界

### 4.1 十二族覆盖表

"覆盖"指：在该判据下 $E_4\ll M^\varepsilon n^5$（即母题对该族成立）。表中"依据"一栏区分机器验证与纸面。

| # | 族 | 判据 | 覆盖依据 | 依据状态 |
|---|---|---|---|---|
| ① | 稠密 / AP | $\mathrm{span}(A)\le n M^{\varepsilon/10}$ | 定理 1：$\lvert A+A\rvert\le2\,\mathrm{span}$ | 机器验证(A1)+一步 |
| ② | 小集 | $n\le M^{9\varepsilon/10}$ | 平凡界 $E_4\le n^8=n^3n^5\le M^{2.7\varepsilon}n^5$ | 初等 |
| ③ | 远窗 | $X\gtrsim L^2$（计数为 0） | 远窗零类：$v3/farwindow/FarWindow.lean$ | 纸面（有 Lean 件，未列 §2） |
| ④ | 有界倍增 | $\lvert A+A\rvert\le M^{\varepsilon/2}n$ | 定理 1 ⟹ `mother_of_small_doubling` | **机器验证** |
| ⑤ | 多项式像 | $A=Q(B)$，$\lvert B+B\rvert\lesssim nM^\varepsilon$ | A2（参数化小倍增） | 纸面（Lean 仅层 1–5） |
| ⑥ | 窗口 | $G\le2\lfloor U/d_0\rfloor J_4$（原文记号；此处的 $U$ 是窗口参数，与 §4.2 的差集 $U$ 无关） | 窗口界 $v3/window/WindowBound.lean$ | 纸面 + $J_4$ **[unverified]** |
| ⑦ | B2 逼近 | $D_A(w)\le n^{3/4}$ | $E_4\ll M^\eta(n^5+n^2D_A(w)^4)$ | 纸面 |
| ⑧ | 有限并的 AP / 区间 | 各块 A1 可算 | 定理 1 + $L^8$ 三角不等式 | 机器验证(A1)+两行 |
| ⑨ | 差层容错 | $\lvert U\rvert\ll T+n$ 且 $d_U\ll[n^4(T+n)]^{1/3}$ | **定理 7**（$T=M^{7/8}$） | 定理 7 机器验证；族的存在性纸面 |
| ⑩ | $L$ 个剩余类 $\bmod K$ | $\lvert A+A\rvert/n\le\frac32(L+1)$ | 定理 1，常数与 $K,M$ 无关 | 机器验证(A1)+初等 |
| ⑪ | 短窗口坍缩 | $E_4=J_4$ | `FarWindow.core_bound` 可一步形式化 | 纸面；适用域 $\subset$ A1 域，**无新覆盖** |
| ⑫ | $E_3$-型 | （判据未见显式记录） | 以定理 3 为输入 | **本文不为其背书**（见 §4.3） |

"覆盖"这个词需要限定：它只表示"在该判据下母题成立"，**不表示**我们已经证明了这些族穷尽了 $[1,M]$ 的所有子集。表中断言"覆盖"的每一行，其依据都落在表 1 的某个机器验证定理或一行初等估计上；反过来，**没有**任何一行断言"该族之外母题成立"。这一点对 ⑤⑥⑪⑫ 尤其重要：它们的依据是纸面或缺失的，因此**不能**计入本文的机器验证成果。

### 4.2 缺口：$U$ 的选取（弥散型）

先澄清 $U$ 与 $d_U$ 的语义：$U$ 是 $\mathbb Z$ 的**任意**有限子集（通常取在 $A-A$ 里），$d_U(A)$ 数的是"差落不到 $U$ 里"的有序差对。两个极端都是退化的：取 $U=A-A$ 则 $d_U=0$，但 $|U|$ 可能达到 $M$ 量级，定理 7 退化成定理 1 的差集版本；取 $U$ 很小则 $|U|\ll T$，但 $d_U$ 接近 $n^2$，三次项 $d_U^3$ 直接给 $n^6$。**所以定理 7 要求 $U$ 同时"小"和"重"**——即前 $T$ 个最重的差要覆盖掉 $A^2$ 里绝大部分对。这是"差层容错"这个名字的由来。

定理 7 是**无条件**的，但要用它换到 $M^{7/8}$ 的增益，需要一个具体的 $U$。所谓蓝队引理是

$$
E_4(P,A)\ \le\ C\,M^{\varepsilon}\big(Tn^4+n^5\big),\qquad T=M^{7/8}.\tag{B}
$$

由定理 7，若存在 $U\subseteq A-A$ 使

$$
|U|\ \ll\ T\qquad\text{且}\qquad d_U(A)\ \ll\ n^{4/3}T^{1/3},
$$

则代入 (1) 立即得 $E_4\ll M^\varepsilon(Tn^4+n^4T)=M^\varepsilon Tn^4$，于是 (B) 在 $n\le T$ 段成立。**$n>T$ 段不在上述推导范围内**：那里 $Tn^4<n^5$，(B) 的右端变成 $n^5$，即退回母题本身，本文对这一段不作任何声称。**精确障碍**：在弥散型差集上，前 $T$ 个最重的差只贡献

$$
\sum_{\text{top }T}r_A(s)\ \approx\ \frac{n^2}{2M^{1/8}}\ \ll\ n^2 ,
$$

于是取 $U$ 为这些重差时 $d_U\approx n^2$，只给 $n^6$——差一个 $M^{1/8}$。这不是技术粗糙，而是结构性的：单远点族 $A=[1,n-1]\cup\{M\}$ 已证明**任何 $(n,M,S)$ 型界都不可能更好**（见 §5.1 与 §5.2 第 10 条）。因此**蓝队引理 (B) 仍未证明**，(1) 的 $|U|$ 依赖在弥散型上"不够用"是本文最实质的局限。

### 4.3 两处必须声明的记账

- ⑫ 族的判据在工作笔记 §84.2 只记了族名，**没有留下显式判据**；本文不把它算作覆盖。
- ⑤ 族依赖 A2（$A=Q(B)$ 的参数化小倍增），而 A2 的 Lean 形式化**只到层 1–5**（`v3/paramdbl/lean/PL1–PL5.lean`，约 2,184 行，层 6 主定理未形式化）。工作笔记里"PL1–PL5 ~2,168 行 / 已形式化"的说法与 `v3/paramdbl/lean/REPORT.md` §3 自相矛盾；本文按 REPORT 处理：**A2 = 纸面**。

---

## 5 反例与死路

### 5.1 三条反例族

**R1（$B\cup C$，杀死"倍增换节省"）.** 取 $M=L^8$、$P=x^3$、$H=L^d$、$Q=M/H$、$B=\{1,\dots,H\}$、$C=\{H,2H,\dots,QH\}$、$A=B\cup C$。则 $n=H+Q-1$、$S=|A+A|\ge QH=M$ 且 $S<2M$；只数 $B$ 内部碰撞即有

$$
E_4\ \ge\ \frac{(H^4)^2}{4H^3}=\frac{H^5}{4}\ \ge\ \frac{n^5}{128}.
$$

$d=5$（$n\asymp M^{5/8}$，正落在缺口段）时，取 $\varepsilon=3\theta/16$、$L\to\infty$ 即知：**任何**形如 $E_4\ll M^\varepsilon n^5(n/S)^\theta$（$\theta>0$ 固定）的估计都是**假的**。$d=7$（$n\asymp T=M^{7/8}$）时 $E_4\gg Tn^4$，说明蓝队引理的指数**临界、无余量**；$A=[1,M]$ 时 $E_4\ge M^5/4$，说明 $n^5$ 项**不能删**。

**必须写清的一点**：R1 **不是**母题的反例，也**不是**本文任何定理的反例，更**不是**覆盖表的反例。它只杀死"想靠 $|A+A|$ 换节省"的那类不等式。把定理 1 代进去，R1 满足 $S\asymp M$，故 $E_4\le M^{1+\varepsilon}n^4$；这与 R1 的下界 $n^5/128$ 完全相容（因 $n\le M$ 给 $n^5\le Mn^4$）。也就是说 R1 落在定理 1 的适用范围**之内**，它并没有给出任何违反覆盖表断言的例子——它否证的是比定理 1 更强、且本身为假的那个不等式。

**R2（Sidon 族，杀死"差值重数控制"）.** 取奇素数 $q$、$u_i=i^2\bmod q$（最小非负余数）、$b_i=2qi+u_i$、$V=\{b_i\}$。若 $b_i+b_j=b_k+b_l$，则 $2q(i+j-k-l)=u_k+u_l-u_i-u_j\in(-2q,2q)$，故 $i+j=k+l$ 且 $u$ 的和相等；模 $q$ 得平方和相等，于是 $\{i,j\}=\{k,l\}$——即**每个和唯一确定下标对**，这正是 Sidon 性质，因而每个非零有向差至多出现一次。但

$$
E_4(V)\ \ge\ \frac{q^8}{8q^2}=\frac{q^6}{8}.
$$

于是任何"非零差值重数 $\le1$ $\Rightarrow$ $O(M^\eta n^5)$"的论证**都是假的**。注意 $V$ **不是**固定三次 $P$ 的值集，故它**不是**母题的反例——这也是它与 R1 的关键区别。

**R3（$A=[1,n-1]\cup\{M\}$，杀死所有 $(n,M,S)$ 型界）.** 一个远点使 $S=|A+A|\ge3n-3$，而 $E_4\approx E_4([1,n-1])=\Theta(n^5)$。注意这里的 $S$ 已经接近最小可能值 $2n-1$（实际 $S=3n-3$），能量却仍在目标量级：在 $n=T$ 处 $E_4$ 已达目标的常数倍。于是**任何以和集大小 $S$ 为参数、且指望"$S$ 大就省"的界在这个族上都不成立**。R3 与 R1 互补：R1 杀死 $S$ 大的一侧（$S\asymp M$ 而 $E_4\ge n^5/128$），R3 杀死 $S$ 小的一侧。数值：$M=256$、$n=128$ 时 $S=381$、$E_4/\text{target}=0.532$。

### 5.2 十一条判死清单（每条给精确死因）

"判死"的含义是：**该路线按其原文的论证结构，已经存在一个可复算的、精确的失效点**——或者是被上述反例族证伪，或者是被证明为与母题/已知公开问题等价（因而不构成约化），或者是链条中出现一处具体的代数错误。它不是"我们不看好这条路"，也不是"这条路已被证明不可能"；清单里没有一条声称母题是假的。

| # | 路线 | 精确死因 |
|---|---|---|
| 1 | `(★)` 超水平集分解 | **与母题严格等价**（双向各两行）；不是约化 |
| 2 | 族⑧ 模约化 | 小 $m$ 墙 + 密度墙 $\Rightarrow$ 需 $n\le M/324$，结构性不可能 |
| 3 | 块拼接（按模 $q$ 分块） | 整数关系 $1^3+1^3+5^3+5^3=1^3+2^3+3^3+6^3=252$；$q\le2\cdot10^4$ 全不可行，$q>1372$ 被杀 |
| 4 | 倍增换节省 | **R1（B∪C 族）证伪**（$\theta>0$ 固定即假）；它只杀不等式，不是母题的反例 |
| 5 | Sidon / 差值重数控制 | **R2 证伪**（重数 $\le1$ 而 $E_4\ge q^6/8$） |
| 6 | 四次题降次（$Q(x)=x^2$） | 只是双射重写；且 $z^4\equiv z^2\pmod{12}$ 使"大平方差"成为**空条件** |
| 7 | $E_4\le E_3(\max r_2)^2$ | **Young 链错**：正确形式是 $\|f*g\|_2\le\|f\|_2\|g\|_1$，不是 $\|f\|_2\|g\|_\infty$；$A=\{1,2,3\}$ 给 $639>372$，区间族比值涨到 43.7 |
| 8 | $S$ 路线 | 同一个 $(M,n,S)$ 上 $E_4$ **差 3 倍**；$S$ 可达 $\approx2M$；定理 1 在区间族上紧到 0.55 |
| 9 | 4-重纤维帽（$\ell^\infty$ 最大纤维） | **等价于四立方最优界**（区间族上严格双向）；四立方已知最好 $N^{11/18}$（二次文献转述，原文未读），缺口 $n^{5/6}$ |
| 10 | 大和集拆分（$S>M^{7/8}$） | $S\ge2n-1$ 恒成立 $\Rightarrow$ $n\ge T/2$ 时"大和集"假设近乎恒真 $\Rightarrow$ 该段 **= 母题**（差常数 3）；且 R3 杀死一切 $(n,M,S)$ 型界 |
| 11 | Freiman / 窗口层数 / Markov | Freiman 阈值 $3n-4$ 与定理 1 的 $3n$ **重合**（穷举 703/703，零新覆盖）；层数差 $M^{5/16}$；Markov 只给坏集密度，平均与逐点差 $\ge3.2M^{3/8}$ |

另有三个"看起来可行、实际循环或失效"的陷阱，本文只提一句以免后人重踩：平台 brief 的"其余切片按线性差获得平均节省"**恰等价于要证的引理**；"删一对"切片对"两侧坐标完全互异"的八元组**没有估计**；Lai–Wu 的两变量 $I_8$ 与本文一变量 $E_4$ 的归一化差 $N^{1/2}$（见 §1.4）。

---

## 6 形式化说明

### 6.1 环境与复现

| 项 | 值 |
|---|---|
| 证明助手 | Lean 4.36.0（commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`） |
| 库 | Mathlib，锁定提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |
| 工程 | `E:\lolygaging\gh\gptcodex\verify310\lean`（`lakefile.toml` + 完整 Mathlib olean 缓存） |
| 编译 | `lake env lean <绝对路径>.lean`；单文件、唯一依赖 `import Mathlib`；本次重跑全部 `EXIT=0`（见 §6.2） |
| 复现 | 见 §6.5 |

### 6.2 公理审计与本次独立重跑

对表 1 七项的主定理以及关键中间件，`#print axioms` 的输出均为

```
depends on axioms: [propext, Classical.choice, Quot.sound]
```

即：**无 `sorryAx`、无自定义 `axiom`、无 `native_decide`**。定理 7 与定理 3 的原样输出（本次重跑捕获）：

```
'E4_le_of_diffLayer_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'E3Bridge.E3Hyp_of_E4Doubling'     depends on axioms: [propext, Classical.choice, Quot.sound]
'E3Bridge.E3_QDS3_eq_E4Doubling'   depends on axioms: [propext, Classical.choice, Quot.sound]
'E3_le_rpow'                       depends on axioms: [propext, Classical.choice, Quot.sound]
'E3_le_rpow_forall'                depends on axioms: [propext, Classical.choice, Quot.sound]
```

**本次撰写时独立重跑了全部十一个交付文件**（不是转录旧日志）：在 `E:\lolygaging\gh\gptcodex\verify310\lean` 下逐文件执行 `lake env lean <绝对路径>`，**全部 `EXIT=0`、0 个 error**，耗时如下表。

| 文件 | 行数 | 耗时 | 结果 |
|---|---|---|---|
| `divbound/E4Final.lean` | 2,381 | 35.4 s | `EXIT=0`，仅 linter warning |
| `e3/E3Main.lean` | 2,564 | 35.0 s | `EXIT=0`，0 error |
| `b1bridge/B1W3Bridge.lean` | 2,703 | 29.5 s | `EXIT=0`，0 error |
| `difflayer3/DL6_HEst.lean` | 2,286 | 32.9 s | `EXIT=0`，0 error |
| `qdsum6/QDSum6.lean` | 1,797 | 33.6 s | `EXIT=0`，0 error |
| `thm1b/Thm1Uncond.lean` | 6,871 | 47.8 s | `EXIT=0`，0 error |
| `b1/B1_Lower.lean`、`b1w2/B1W2_{Mu,Mean,Expand8,Assemble}.lean` | 661 + 4,569 | — | 均 `EXIT=0` |

公理探针的内置情况需要说明：`thm1b/Thm1Uncond.lean`（13 条）、`e3/E3Main.lean`（6 条）、`qdsum6/QDSum6.lean`（6 条）**文件内自带** `#print axioms`，故上面两段的公理结论是本次重跑的**第一手输出**；`divbound/E4Final.lean`、`b1bridge/B1W3Bridge.lean`、`difflayer3/DL6_HEst.lean`、`b1/B1_Lower.lean` 的正文里**不含**探针，其公理结论来自 `v3/divbound/types_check.txt` 的既有记录（其中 `E4_le_card_add_mul` 的公理行已逐字落盘），加上一个结构性论证：这些文件内既无 `axiom` 声明、也无 `sorry`（见下），因此在 Mathlib 上 `#print axioms` 只可能报告那三条标准公理。

对上述十一个文件做过关键词扫描（含注释），`sorry`／`admit`／`axiom` 均为 **0 次命中**——这也解释了为什么上表的公理集合里不出现 `sorryAx`。

### 6.3 规模

表 1 七项按交付文件行数合计 **23,171 行**（2,381 + 2,703 + 2,564 + 2,286 + 4,569 + 1,797 + 6,871）。另有无条件下界件 `b1/B1_Lower.lean`（661 行）、中间件 `divbound/E4Cauchy.lean`（1,158 行）与 `divbound/L1_Tau.lean`（252 行）。**注意**：行数按文件计，各文件是"自包含单体"（后项以前项原文为前缀），因此**并非互不相交**的代码量。

**行数口径与一处更正.** 上表数字按"编辑器显示行数"（`StreamReader.ReadLine` 语义，末行无换行符亦计一行）逐文件核过。两处需要说明：(i) `QDSum6.lean` 内含一处孤立 CR，严格按 CR 断行会显示 1,798 行，本文沿用工作笔记与通行口径的 **1,797**；(ii) 定理 7 的文件 `Thm1Uncond.lean` 实测 **6,870–6,871 行**（`wc -l` 6,870，工作笔记与 `thm1b/REPORT.md` 均记 6,871），本文取 **6,871**。此前的内部任务清单在此处记 "5,918 行"，该数字不成立于当前仓库——`thm1b/` 下只有 `Thm1Uncond.lean`（6,871）与 `bridge_test.lean`（115），旧版 `Thm1Final.lean` 按工作笔记是 4,158 行；5,918 可能是某个已删除的中间版本留下的数字。**本文以磁盘上的实际文件为准**。

工作笔记 `MEMO-全文.md` 曾给出"七项合计 20,458 + 6,871 = 27,329 行"的记账，其中 20,458 一项用的是旧版 `Thm1Final.lean`（4,158 行）而 6,871 又是 `Thm1Uncond.lean` 的行数，两处**重复计入了前六个文件的 16,300 行**。本文按"表 1 七个交付文件实际行数之和 = 23,171"记账；这是本文对工作笔记的一处纠正。

### 6.4 三条必须声明的形式化局限

1. **"重精化"而非"独立重证".** `thm1b/Thm1Uncond.lean`（6,871 行）= `thm1/Thm1Final.lean` 全文逐字 + `e3/E3Main.lean` 全文逐字（各删自己那行 `import`）+ 新增 128 行桥接。同理 `E3Main.lean` 含 `E4Final.lean` 全文。新增的数学内容只有桥接（`E3Bridge.E3_QDS3_eq_E4Doubling`，用显式互逆映射而非 `card_bij`，以避开跨版本签名不稳）。**故"6,871 行"不等于"6,871 行新数学"。**
2. **定理 2 的上界是条件陈述.** Lean 中它带 `A1Hyp (E4 P)`（因编译方式不支持跨目录 `import`）；把它与定理 1 接线是**一行**的数学推论，但没有形成单一 Lean 定理。本文不把它写成"无条件的 Lean 定理"。
3. **定理 6 以 `E3Hyp` 为参数**（`QDSumHyp_final` 的签名）；该参数在定理 7 中被 `E3Bridge.E3Hyp_of_E4Doubling` 消去。故"7 无条件、6 条件于 3"是准确的记账。

### 6.5 复现命令

```powershell
$env:PATH = "D:\Git\cmd;C:\Python314;C:\Python314\Scripts;" + "$env:USERPROFILE\.elan\bin;" + $env:PATH
cd E:\lolygaging\gh\gptcodex\verify310\lean
lake env lean E:\lolygaging\gh\deepseek\work-goldbach\v3\divbound\E4Final.lean
lake env lean E:\lolygaging\gh\deepseek\work-goldbach\v3\e3\E3Main.lean
lake env lean E:\lolygaging\gh\deepseek\work-goldbach\v3\b1bridge\B1W3Bridge.lean
lake env lean E:\lolygaging\gh\deepseek\work-goldbach\v3\difflayer3\DL6_HEst.lean
lake env lean E:\lolygaging\gh\deepseek\work-goldbach\v3\qdsum6\QDSum6.lean
lake env lean E:\lolygaging\gh\deepseek\work-goldbach\v3\thm1b\Thm1Uncond.lean
```

单文件载入 Mathlib olean 约 22–25 s（与文件大小基本无关），大文件本体另需数十秒。上面六条命令在本次撰写时**全部实跑并返回 0**（耗时见 §6.2 的表）；追加 `b1/B1_Lower.lean` 与 `b1w2/B1W2_*.lean` 即覆盖十一个交付文件。

---

## 7 参考文献

[1] **K. Hughes, T. D. Wooley**, *Discrete restriction for $(x,x^3)$ and related topics*, **International Mathematics Research Notices** 2022, no. 20, 15612–15631. DOI `10.1093/imrn/rnab113`；arXiv:`1911.12262`（v1, 2019-11-27）。本文引其 **Theorem 4.1 的 (4.1)、(4.2)**、紧随其后的三条说明、**Conjecture 4.2**，以及 §3 的 (3.7)、(3.10)、Lemma 2.2、Lemma 3.5。**证据级别：arXiv v1 本地全文（894 行）逐字核对；IMRN 排版版未读，页码以期刊版为准。**

[2] **Xudong Lai, Hongxu Wu**, *An improved estimate for discrete $L^8$ restriction on the cubic curve*, arXiv:**2611.32210**v1 [math.CA], 2026-11-24。摘要逐字给出 $\int_{[0,1]^2}|\sum_{n\le N}b_ne(nx+n^3y)|^8\ll_\varepsilon N^{1/2-1/47500+\varepsilon}(\sum|b_n|^2)^4$。**证据级别：摘要 + 片段（Proposition 2.2 / Remark 3.2），全文未逐段核。**

[3] **Adam Cushman, Ciprian Demeter, Shukun Wu**, *Near optimal three-fold additive energy bound for points on convex curves*, arXiv:**2608.12316**（v2, 2026-08-14）。结论 $J_3(P)\ll_\varepsilon|P|^{3+\varepsilon}$（严格凸图上的点集）。**证据级别：摘要 + 片段 + 二手引述；勿引中间量 $|X|^{10/3}$。**

[4] **Theresa C. Anderson, Bingyang Hu, Yu-Ru Liu, Alan Talmage**, *Bounds on 10th moments of $(x,x^3)$ for ellipsephic sets*, University of Waterloo, 2023（UWSpace）。摘要原话定义 "small digit sumsets"（$|A+A|\le K|A|$）并声明它"allows us to improve the general bounds obtained by Hughes and Wooley"。**证据级别：摘要 + 二手引述，定理编号未核。**

[5] **Kirsti D. Biggs**, *Efficient congruencing in ellipsephic sets*, **Acta Arithmetica** 200 (2021) 331–348。DOI `10.4064/aa191216-8-2`；arXiv:**1912.04351**。**证据级别：摘要 + 片段。**

[6] **I. Althöfer, D. Chen, A. Perelli, J. Pintz**, *The exceptional set of Goldbach numbers among polynomial values*, arXiv:**2611.09386**v1 [math.NT], 2026-11-06。本文引其 **Theorem F（式 (3.6)）**、式 (4.4)、(4.6)、(4.7) 与 $\alpha_k=(k+2b)/q$ 的记账。**证据级别：本地全文（648 行）逐字核对。**

**（二手转引，未核原文）** Hua 1938（$E_4([1,M])\ll M^{5+\varepsilon}$）、R. C. Vaughan, *On Waring's problem for cubes*, J. Reine Angew. Math. **365** (1986) 122–170（经 [1] 的 [13] 转引，是 $n^5$ 的来源）、T. D. Wooley, PLMS (3) **118** (2019) Corollary 1.4（经 [6] 的 Theorem D 逐字转引）——本文仅在前述位置提到，不承担其正确性。

---

**致谢与分工.** 本报告汇总自工作库 `work-goldbach/` 的已证资产（`MEMO/01-已证资产.md`、`02-死路与反例.md`、`05-论文与文献.md`、`MEMO-全文.md` 共 3,277 行）与 `v3/` 下的 Lean 交付件。本文只写论文，未改动任何 Lean 文件。

**未来工作（按优先级）.** (i) 把定理 1 与定理 2 上界接成单一 Lean 定理（一行数学，需解决跨目录 `import`）；(ii) 弥散型上的 $U$ 选取——这是蓝队引理的**唯一**剩余缺口，且受 §5.1 R3 与 §5.2 第 10 条的结构性限制；(iii) 把 A2 补到层 6，使覆盖族⑤从纸面升级为机器验证；(iv) 用 `E3` 机器验证件替换覆盖族⑫的"判据缺失"。
