# Bedrock Atlas

**What does everything we know stand on?**

An interactive atlas of the assumptions underneath two things people usually take as solid: the physical world as an observer sees it, and the whole numbers. Every claim in the atlas carries a status: given, chosen, machine-checked, hand-checked, taken on trust, partly tested, guess, empty, or wrong. Nothing here claims a new theorem. The point is to make the unstated parts visible so they can be examined.

*Tiếng Việt ở cuối trang.*

## What is in here

| Folder | Contents |
| --- | --- |
| `site/` | The interactive page (`index.html`, English and Vietnamese) and the longer written synthesis on the structure of the integers (`tong-hop-cau-truc-so-nguyen.html`, Vietnamese). Plain HTML, no build step. |
| `lean/` | Lean 4 + Mathlib proofs behind the entries marked "machine-checked" on the number side. |
| `python/` | Small finite experiments and searches, with their saved output in `python/results/`. |
| `tools/demo-video/` | The scripts that recorded the 30-second demo and synthesized its soundtrack. |

The physics side of the atlas points to a separate repository, [cut-sim](https://github.com/loveless2001/cut-sim).

## The page

Open `site/index.html` in a browser. You choose where to stand:

- **Inside the universe (the observer):** start from a falling apple and dig down, one question per layer.
- **Outside (the builder):** start from nothing and build upward, one layer at a time.

There are five layers and 43 assumptions. In the overview you can pull one out and see what else comes loose. Three small labs at the bottom let you try the ideas by hand.

## The proofs

Requires [elan](https://github.com/leanprover/elan). The toolchain (`leanprover/lean4:v4.32.1`) and the Mathlib revision are pinned.

```sh
lake exe cache get   # downloads prebuilt Mathlib, several GB
lake build
```

| File | Subject |
| --- | --- |
| `KnobClassification.lean` | Maps `ℕ → R` respecting products and primitive sums are classified on `n > 1` by an idempotent, `e² = e`. |
| `Compatibility.lean` | Compatibility of arithmetic derivatives with sums; the collapse result. |
| `Unification.lean` | The collapse result derived again from the classification, so the two are one statement. |
| `Cocycle.lean` | The defect `F(a) + F(b) − F(a+b)` as a cocycle. |
| `SumProductNetworks.lean` | Small networks of sum and product relations. |
| `PositiveBranches.lean` | Positive solution branches. |
| `HaiNut.lean` | The two-button model: commuting invertible moves with `3A = 2B` (written `a³ = b²`) force a common unit step. |
| `StepsAndScale.lean` | Steps and scale, core Lean only. |

The only axioms used are `propext`, `Classical.choice` and `Quot.sound`.

## The experiments

Python 3.10 or later. Four scripts use only the standard library; the other three need SymPy.

```sh
pip install -r python/requirements.txt
python python/experiment.py > out.json
```

| Script | Saved output |
| --- | --- |
| `experiment.py` | `results/results.json` |
| `relation_presentation.py` | `results/relation_results.json` |
| `positive_branches.py` | `results/positive_branches_results.json` |
| `sum_product_networks.py` | `results/network_results.json` |
| `hai_nut.py` | `results/hai_nut_ket_qua.json` |
| `check_knobs.py`, `buoc_va_ti_le.py` | print to the terminal |

## Caveats

- The Bible verses on the page are abridged and were quoted from memory. Check them against a printed text before reusing.
- The stories about Newton's apple, Galileo and the turtles are told as anecdotes, not as history.
- The written synthesis mentions `AbcInequalityRationals.lean`, which is not part of this repository.

---

## Tiếng Việt

**Mọi thứ ta biết đứng trên thứ gì?**

Đây là một atlas tương tác về những giả định nằm dưới hai thứ ta thường coi là chắc chắn: thế giới vật lý mà người quan sát thấy, và các số nguyên. Mỗi mệnh đề trong atlas đều có nhãn trạng thái: phải có sẵn, tự chọn, máy đã kiểm, người đã kiểm, tin người trước, mới thử một phần, đoán, còn trống, hoặc đã sai. Repo này không tuyên bố định lý mới nào. Mục đích là làm lộ những phần ngầm định ra để ai cũng có thể xem xét.

- `site/`: trang tương tác (`index.html`, hai ngôn ngữ) và bài tổng hợp về cấu trúc số nguyên.
- `lean/`: các chứng minh Lean 4 + Mathlib đứng sau những ô "máy đã kiểm" ở phía số học.
- `python/`: các phép thử hữu hạn và kết quả đã lưu.
- `tools/demo-video/`: script quay video demo và tổng hợp nhạc nền.

Phía vật lý của atlas dẫn sang repo [cut-sim](https://github.com/loveless2001/cut-sim).
