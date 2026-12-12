# 奏哥的 AI 数学研究台

[English](README.md) · [成果目录](CONTENTS.md) · [版本记录](HISTORY.md)

原创论文与说明采用 CC BY 4.0，原创代码采用 Apache-2.0。第三方材料按各自许可使用。[许可与署名要求](LICENSE.md)

我们借助 AI 研究开放数学问题，记录证明、反例、部分定理和仍然存在的困难。每组成果尽量附上可独立检查的数学陈述、文献出处和复现材料。

## 论文下载

| 论文 | 阅读与下载 |
|---|---|
| [001 · I · 单位分数子集和](preprints/001-reciprocal-subsums/README.md) | [PDF](preprints/001-reciprocal-subsums/Manuscript.pdf) · [LaTeX](preprints/001-reciprocal-subsums/Manuscript.tex) · [网页版](preprints/001-reciprocal-subsums/Manuscript.md) |
| [001 · II · 更窄的素数分母归约](preprints/001-reciprocal-subsums/companions/Part-II/Manuscript.md) | [PDF](preprints/001-reciprocal-subsums/companions/Part-II/Manuscript.pdf) · [LaTeX](preprints/001-reciprocal-subsums/companions/Part-II/Manuscript.tex) · [网页版](preprints/001-reciprocal-subsums/companions/Part-II/Manuscript.md) · [中文摘要](preprints/001-reciprocal-subsums/companions/Part-II/摘要.md) · [核验范围](preprints/001-reciprocal-subsums/companions/Part-II/Evidence.md) |
| [001 · III · 允许删列的逼近与分离](preprints/001-reciprocal-subsums/companions/Part-III/Manuscript.md) | [PDF](preprints/001-reciprocal-subsums/companions/Part-III/Manuscript.pdf) · [LaTeX](preprints/001-reciprocal-subsums/companions/Part-III/Manuscript.tex) · [网页版](preprints/001-reciprocal-subsums/companions/Part-III/Manuscript.md) · [中文摘要](preprints/001-reciprocal-subsums/companions/Part-III/摘要.md) · [核验范围](preprints/001-reciprocal-subsums/companions/Part-III/Evidence.md) |
| [002 · 陈氏表示](preprints/002-chen-windows/README.md) | [PDF](preprints/002-chen-windows/Manuscript.pdf) · [LaTeX](preprints/002-chen-windows/Manuscript.tex) · [网页版](preprints/002-chen-windows/Manuscript.md) |
| [003 · 素数改权](preprints/003-fixed-layers/README.md) | [PDF](preprints/003-fixed-layers/Manuscript.pdf) · [LaTeX](preprints/003-fixed-layers/Manuscript.tex) · [网页版](preprints/003-fixed-layers/Manuscript.md) |

## Erdős 第 312 题的两篇续稿 · v1.2.1

第二篇缩小了原题等价归约中剩余的素数范围。第三篇找到同一排列，使一系列长度的前缀在删去少量任意项后，仍可从下方逼近整段目标。第三篇还比较了三种分离保证。原题仍未解决。

[两篇续稿](preprints/001-reciprocal-subsums/companions/README.md) · [中文研究说明](preprints/001-reciprocal-subsums/companions/研究说明.md) · [修订记录](preprints/001-reciprocal-subsums/companions/Changes.md)

两篇续稿提供纸面证明。下文的 Lean 核验范围限于第一篇。

## 两篇哥德巴赫相关预印本

两篇均为第 1 版，提供纸面证明、中文摘要及可复算的 Python 程序。完整 Lean 形式化待补。两篇都没有解决二元哥德巴赫猜想。

| 编号 | 主要结论 | 阅读 |
|---|---|---|
| 002 | 在固定比例区间内，对每个充分大偶数给出陈氏表示的数量下界。补数可以是素数或两个互异素数之积，每个素因子都大于 $N^{0.27}$。 | [中文摘要](preprints/002-chen-windows/摘要.md) · [英文论文](preprints/002-chen-windows/Manuscript.md) · [核验范围](preprints/002-chen-windows/Evidence.md) |
| 003 | 把所有有素数补数的源素数权重置零后，普通整除统计还能保持到什么程度？对任意固定的可调整层数，真实素数、连续模型与有限网格给出同一临界值。 | [中文摘要](preprints/003-fixed-layers/摘要.md) · [英文论文](preprints/003-fixed-layers/Manuscript.md) · [核验范围](preprints/003-fixed-layers/Evidence.md) |

## 001 · 第一篇 · 用单位分数的子和逼近 1

给定一批可以重复的单位分数，总和超过 $K$。从中挑出若干项，使它们的和不超过 1。我们能保证离 1 有多近？

**定理 A** 将 Korsky 第二版预印本中的误差指数从 $\sqrt{K\log K}$ 提高到 $\sqrt K\log K$ 的量级。

**定理 B** 证明原问题等价于一类受限素数分母的线性质量上界。要解决 Erdős 第 312 题，仍需证明这个上界或找到反例。

[中文摘要](preprints/001-reciprocal-subsums/摘要.md) · [英文论文](preprints/001-reciprocal-subsums/Manuscript.md) · [Lean 工程](preprints/001-reciprocal-subsums/lean/README.md)

两项定理均已形式化，56 个模块完成本地编译、内核重放和团队内部独立复编。外部同行审阅与原创性优先权待确认。[核验范围](preprints/001-reciprocal-subsums/lean/Verification.md)

第 6 版署名 ZougeKanade，项目名为 Zouge Mathematics。OpenAI Codex 参与研究，DeepSeek 审读了早期材料。引用时请注明成果编号、稿件版本和 Git 提交。[贡献与使用说明](ATTRIBUTION.md) · [核验证据](preprints/001-reciprocal-subsums/Evidence.md)
