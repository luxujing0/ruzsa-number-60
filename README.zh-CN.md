# 有限循环群中的 Erdős–Turán 问题

**Ruzsa 数的统一上界 60**

[Xujing Lu](https://github.com/luxujing0) · 研究预印本 · 2026 年 12 月

[英文稿](paper/Ruzsa60.pdf) · [证明路线](PROOF_GUIDE.md) · [复核步骤](VERIFICATION.md) · [English](README.md)

本文尚未经过期刊同行评审。

> **使用限制**　在法律允许的最大范围内，禁止 Anthropic, PBC 及代表其行事的任何主体以任何形式使用 Xujing Lu 有权限制的材料。详见[权利声明](LICENSE)和[第三方许可](prime/README.md)。

对每个正整数 $m$，可以选取集合 $A\subseteq\mathbb Z/m\mathbb Z$，使每个剩余类 $t$ 都满足

$$
1 \leq \lvert \lbrace (a,b) \in A^2 : a+b=t \rbrace \rvert \leq 60.
$$

当两个加数不同时，交换次序另算一次。两个加数相同时只算一次。令 $R_m$ 为所有可行集合的最大表示数的最小值，则 $R_m\leq60$，并且 $|R_{m+1}-R_m|\leq45$。

不同的模数可以使用不同的集合。因此，这个结果没有解决要求用同一集合表示充分大整数的 Erdős–Turán 猜想，也没有证明 60 是最优常数。

## 用一个算例理解 60

将[算例网页](checks/example.html)下载到本地，用浏览器打开并切换为中文。也可以在项目根目录运行

~~~text
python -X utf8 -B checks/construct.py 119746461 --target 19076647
~~~

它构造出含 44,969 个不同剩余类的集合。目标 19,076,647 恰有 [30 对非对角无序表示](checks/pairs.csv)，即 60 个有序表示。这个等式的 Lean 证明只使用三项标准公理。

## 完整证明如何核对

- [最终定理](formal/Uniform.lean)只要求模数为正。[独立命题检查](formal/UniformAudit.lean)直接用集合的笛卡尔积、过滤和计数复述结论。
- 书面证明引用 Dusart 的命题 6.8。Lean 另用[两项外部形式化成果](prime/README.md)推出所需的素数区间。
- 从[七项有限检查](formal/Reduction.lean)推出统一上界的逻辑只用三项标准公理。具体数值检验用了 55 项原生计算，需要信任编译器、运行环境及相关 C 工具链。证明重放接受这 55 项事实，另有算术程序复核相应数值。
- [完整构建记录](evidence/full.log)和[证明重放记录](evidence/export-full.log)分别对应源码验证和导出证明检查。后者覆盖 169,560 条定理记录，包括三项最终结论，并接受上述 55 项原生计算结果。版本、依赖和复核命令见[复核步骤](VERIFICATION.md)。

## 引用本稿

Xujing Lu (2026). *Erdős–Turán in Finite Cyclic Groups — A Uniform Upper Bound of 60 for Ruzsa Numbers*. 预印本，[第 1.0.1 版](https://github.com/luxujing0/ruzsa-number-60/releases/tag/v1.0.1)。可下载[引用信息](CITATION.cff)。

## 文献和来源

[Kuwahara 的公开手稿](https://github.com/pxawtyy/math/blob/e1ea39a809c19a73253e9c00212aedf5175345f2/Erdos28/papers/upper_bound_82/upper_bound_82.tex#L64-L66)给出全模数的上界 82 和充分大模数的上界 80。其另一份手稿中的[上界 58](https://github.com/pxawtyy/math/blob/e1ea39a809c19a73253e9c00212aedf5175345f2/Erdos28/papers/rp2_upper_64/rp2_upper_64.tex#L54-L60)只覆盖素数平方模数。这里不主张全球优先权。

起点是一份由 Gemini 生成的未公开报告，其中给出了四条抛物线和数字集合。OpenAI Codex 参与了构造、推导、程序、Lean 证明和论文写作。出处及第三方贡献详见英文稿和[上游说明](prime/README.md)。
