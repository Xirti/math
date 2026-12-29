# 来源与竞品核查｜2026-12-29
**状态用语：** 原论文所声称的结论、经同行审阅的既有结果、本文做的系数环计算和候选桥梁，须分别看待。未检到同目标的一般证明≠证明全网没有竞品。GitHub main 会移动，查关键字/TeX 标签比抄行号可靠。

## 新方法及边界
* OpenAI, [Artin twists and the equivariant Birch and Swinnerton-Dyer conjecture](https://github.com/openai/math/tree/main/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026)，2026-12-25。查 [TeX](https://raw.githubusercontent.com/openai/math/main/preprints/Artin-twists-and-the-equivariant-Birch-and-Swinnerton-Dyer-conjecture-December-25-2026/build/main.tex)：定理 th:artin、推论 cor:artin-coefficient；引言论 Burns–Macías Castillo (iv)；一般相位与经典等变不变量比较未闭合，个别诱导例外已知。查[官方 Lean 范围](https://github.com/openai/math/blob/main/lean/docs/387.md)。
* OpenAI, [SAC II: Comparison to Galois cohomology](https://github.com/openai/math/tree/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026)，查[原始TeX](https://raw.githubusercontent.com/openai/math/main/preprints/Synthetic-arithmetic-cohomology-II-Comparison-to-Galois-cohomology-December-25-2026/build/main.tex)的 c:derived：有限范畴系数图的导出恢复，BG 可保留给定的群作用。不能从 up to isomorphism 推出同一 zeta 基。
* OpenAI, [SAC III: Periods, heights and regulators](https://github.com/openai/math/tree/main/preprints/Synthetic-arithmetic-cohomology-III-Periods-heights-and-regulators-December-25-2026)：高度、周期、调节子和整基的比较论文，公式有各自假设，并非这里一般整群环定向的现成证明。

## 既有数学，防止重复
* D. Burns & M. Flach, [Tamagawa numbers for motives with (non-commutative) coefficients](https://ems.press/journals/dm/articles/8965043), Doc. Math. 6 (2001) 501–570：Conj. 4，§4.5 Prop. 4.1 (50),(51) 商和限制的 TΩ 函子性；§3.3 自然投射结构。
* D. Burns & D. Macías Castillo, [On refined conjectures of Birch and Swinnerton-Dyer type for Hasse-Weil-Artin L-series](https://nms.kcl.ac.uk/david.burns/web_page/rbsd-arXiv.pdf)：Conj. 3.3，Remarks 3.6, 3.9, A.3；Cor. A.2 是较弱版本与传统整 ETNC 的比较，勿混为所有强式无条件等价。
* W. Bley, [Numerical evidence for the equivariant Birch and Swinnerton-Dyer conjecture, II](https://www.math.lmu.de/~bley/etncII.pdf)，§5 Props. 5.2, 5.4 给循环 p 群递推单位同余及扭障碍正合列。本文基础方阵非新。
* W. Bley & D. Macías Castillo, [Congruences for critical values of higher derivatives](https://arxiv.org/abs/1405.5001) 及 [Part III](https://doi.org/10.1017/S0305004121000657)：在技术前提下与显式校正的等变调节子同余。不能把本项目的群环测试当作首次提出的算术同余。
* Burns, Macías Castillo & Wuthrich, [On the Galois structure of Selmer groups](https://arxiv.org/abs/1505.04635)：有实质性的已知条件算术实例。与这里未附条件的广泛目标不同。
* G. Higman, [The units of group-rings](https://doi.org/10.1112/plms/s2-46.1.231)；J. Lee, [Characterization of a cyclic group ring in terms of character values](https://doi.org/10.4134/CKMS.2015.30.1.001)。分量根单位和整数群环的关系、循环群环的像不是新发明。

## 社区与抢先检查
* [we-solve 全 Burns–Flach Conjecture 4](https://we-solve.github.io/problems/equivariant-tamagawa-number-conjecture-burns-flach-conjecture4-package/) 当日标为 Open / LLM Open / unverified，有一条无解答主张的旧记录。社区目录不是数学审稿或优先权证明。页面问题比本文动机的首项等式更广。
* Requirebuzz, [Equivariant Iwasawa determinants, v1, 2026-12-28](https://hexagonmath.org/pdf/2612.10245v1)，摘要及 Part I 明称奇素数、指定符号、非正 Tate twist 的有限层 ETNC；作者标为待审提案，未主张二进结论。与 h¹(A_F)(1) 的一般整 BSD 首项之算术目标不等同。存在工具重叠，不以年份或同现 ETNC 一词推断已解决。
* 本轮核查的是公开可索引材料，不保证不存在未索引文件或私人手稿，也未证明本报告的初等推论全球首创。
