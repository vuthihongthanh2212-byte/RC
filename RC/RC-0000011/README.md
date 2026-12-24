# RC-0000011. Tần suất của các lân cận trong (Định lý 11)

Nguồn: Mục 3, Định lý 11 của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University).

## Vấn đề

Phóng to ngẫu nhiên vào một mảnh con, mỗi lân cận xuất hiện với tần suất nào?

## Khẳng định

- Bốn mảnh con của mảnh kiểu (a, b) có kiểu (−2a, e₀), (e₀, −2b), (e₀, −2b), (−2b, e₀).
- Xích Markov hữu hạn, bất khả quy, có đúng một phân phối dừng: tổng các trọng số 2^{−j−1}.
- 16 ∤ q: tần suất 1/(2^P − 1) cho (e₀, e₀) và 2^{P−1−j}/(2^P − 1) cho (e₀, e_j), (e_j, e₀).
- P ≥ 2: hai kiểu (e₀, e₁) và (e₁, e₀) chiếm hơn một nửa.

## Lập luận

Kiểm tra trực tiếp tính dừng của trọng số. Tính duy nhất suy từ việc hai phân phối biên bị co qua mỗi bước.

## Hình thức hóa

Mã nguồn: [`SlidingTiles/RC0000011.lean`](../../SlidingTiles/RC0000011.lean), namespace `SlidingIFS`.

| Định lý Lean | Nội dung |
|---|---|
| `child_type` | kiểu của mảnh con |
| `theorem_11` | bất khả quy, tồn tại và duy nhất phân phối dừng |
| `explicit_frequencies`, `two_types_majority` | công thức tường minh |

## Quan hệ

Phụ thuộc: [RC-0000001](../RC-0000001/README.md), [RC-0000002](../RC-0000002/README.md), [RC-0000003](../RC-0000003/README.md), [RC-0000004](../RC-0000004/README.md), [RC-0000005](../RC-0000005/README.md), [RC-0000006](../RC-0000006/README.md), [RC-0000007](../RC-0000007/README.md), [RC-0000008](../RC-0000008/README.md), [RC-0000009](../RC-0000009/README.md), [RC-0000010](../RC-0000010/README.md).

## Kiểm chứng

Xem [verification.txt](verification.txt). Chạy lại: `lake build SlidingTiles.RC0000011`.

## Giới hạn

- "Tần suất" là phân phối dừng của xích, như định nghĩa trong bài; định lý ergodic cho đường đi ngẫu nhiên không được hình thức hóa.

## Hướng mở rộng

Entropy của xích theo q.
