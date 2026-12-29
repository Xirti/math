# 等变 Tamagawa 数猜想

[返回研究目录](../README.md) · Equivariant Tamagawa number conjecture

## 第 001 轮 · 2026-12-29

**[阅读报告：为什么逐个字符的首项仍不等于整 ETNC](rounds/ETNC-001.md)**

设 F/k 为有限 Galois 扩张，G 为其 Galois 群。本轮研究带自然 G 作用的阿贝尔簇动机 h¹(A_F)(1)，考察各表示上的行列式坐标能否来自同一个整群环单位。

| 情形 | 本轮进展 |
| --- | --- |
| 二阶循环群 C₂ | 在完整标量 BSD 及必要的动机比较等前提下，给出条件性检测引理。 |
| 九阶循环群 C₉ | 构造一个人工群环元素，展示真子群与真商的检测会遗漏的障碍。该算例不涉及实际 L 值反例。 |

本轮没有证明一般 ETNC，也没有发现算术反例。研究记录未经同行评审，不主张历史首创。

[成果边界](RESULTS.md) · [文献与优先权核查](SOURCES.md) · [后续研究问题](NEXT.md)

## 复算有限群环算术

在本目录下使用 Python 3.10 或更高版本运行，依赖仅限标准库。

```sh
python checks/check_round_001.py
```

对照[脚本](checks/check_round_001.py)与[实跑记录](checks/verified.txt)可核实有限枚举结果。脚本未验证 L 函数等式，本轮也未进行 Lean 形式化。
