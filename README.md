# 数学研究手稿与计算验证

Research manuscripts and reproducible computations in graph theory and arithmetic geometry.

## 论文与报告

| 研究问题 | 进展 | 阅读正文 |
| --- | --- | --- |
| [正则多重图的完美匹配双覆盖](berge-fulkerson-13d/) | 中英文手稿 · 两个充分条件 | [中文 PDF](berge-fulkerson-13d/output/pdf/paper-zh.pdf) · [English PDF](berge-fulkerson-13d/output/pdf/paper-en.pdf) |
| [距离遗传图的奇度诱导划分](three-colours-dh/) | 独立公开问题 · 三色最优上界（工作稿） | [English PDF](three-colours-dh/three-colours-dh.pdf) · [复核材料](three-colours-dh/review-dossier.md) |
| [亏格二曲线族中的两个独立调节子](two-independent-regulators/) | 英文初稿 · 尚未同行评审 | [English PDF](two-independent-regulators/two-regulators.pdf) |
| [等变 Tamagawa 数猜想](equivariant-tamagawa-number/) | 首轮研究 · 条件性结果与算例 | [中文报告 ETNC-001](equivariant-tamagawa-number/rounds/ETNC-001.md) |

## 结论与范围

### Perfect matching double covers in regular multigraphs

广义 Berge–Fulkerson 猜想问，能否选出一组完美匹配，使每条边恰好出现两次。手稿给出两条充分条件，一条要求完美匹配锥中相应最小面的线性维数至多为 13，另一条使用奇割判据。一般情形超出本文范围。

[中文证明补充](berge-fulkerson-13d/output/pdf/supplement-zh.pdf) · [English supplement](berge-fulkerson-13d/output/pdf/supplement-en.pdf) · [按维数查找证明](berge-fulkerson-13d/PROOF-MAP.md) · [核验记录](berge-fulkerson-13d/VERIFICATION.md)

### Three colours suffice for prescribed degree parities in distance-hereditary graphs

在研究匹配覆盖猜想的过程中，作者考察了 Belmonte 和 Sau 提出的一个独立问题。距离遗传图的每个连通分量都有偶数个顶点时，至少需要多少种颜色，才能保证每个顶点都有奇数个同色邻点？手稿给出的统一上界是三种，且有图恰好需要三种。更一般的定理允许逐点指定奇偶性。

[问题来源与定理范围](three-colours-dh/README.md) · [LaTeX 源码](three-colours-dh/three-colours-dh.tex) · [内部复核与验证程序](three-colours-dh/review-dossier.md#standalone-verification-code)

### Two independent regulators in a genus-two pencil

初稿通过调节子矩阵行列式的渐近式，论证两个实调节子在充分大的正整数参数下线性无关。文中没有给出参数的有效下界，也未确定动机上同调的精确秩。

[LaTeX 源码](two-independent-regulators/two-regulators.tex) · [有限域计算](two-independent-regulators/verify_reductions.py) · [编译说明与预期输出](two-independent-regulators/README.md)

### Equivariant Tamagawa number conjecture

逐个表示得到的首项信息，能否在同一个整群环上相容？首轮报告给出二阶循环群的条件性检测引理，并用九阶循环群的人工算例展示检测的局限。报告未证明一般猜想，也未给出算术反例。

[已得结果与限制](equivariant-tamagawa-number/RESULTS.md) · [参考文献](equivariant-tamagawa-number/SOURCES.md) · [后续问题](equivariant-tamagawa-number/NEXT.md)

## 快速复核

在仓库根目录使用 Python 3.10 或更高版本运行以下命令，无需安装第三方包。

```sh
python berge-fulkerson-13d/verify.py --manifest-only
python two-independent-regulators/verify_reductions.py
python equivariant-tamagawa-number/checks/check_round_001.py
```

第一条命令核对完美匹配双覆盖项目的文件校验值，后两条分别复算有限域数据和有限群环算术。另见[双覆盖的计算证书与 Lean 4 复核步骤](berge-fulkerson-13d/README.md)和[距离遗传图三色定理的三项检查](three-colours-dh/README.md#计算复核)。各项检查只覆盖注明的部分，完整论证请参阅对应手稿。
