# RC-0000004. Độ lệch của các đường và quy tắc thước kẻ (Bổ đề 2)

Nguồn: Mục 2, Bổ đề 2 và công thức (3) của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University).

## Vấn đề

Hai hàng kề nhau lệch nhau bao nhiêu, và độ lệch đổi ra sao khi chia tiếp?

## Khẳng định

- Đường mới có độ lệch 4c = 8α/3; đường cũ có độ lệch e nhận độ lệch −2e (mod 1).
- Đường ở độ cao −k2⁻ⁿ có độ lệch e_j, với 2^j là lũy thừa lớn nhất của 2 chia hết k.

## Lập luận

Tính f₁⁻¹f₂ và f₂⁻¹τf₁, rồi quy nạp theo mức.

## Hình thức hóa

Mã nguồn: [`SlidingTiles/RC0000004.lean`](../../SlidingTiles/RC0000004.lean), namespace `SlidingIFS`.

| Định lý Lean | Nội dung |
|---|---|
| `lemma_2_new`, `lemma_2_old` | Bổ đề 2 |
| `consecutive` | độ lệch của hai hàng liên tiếp |
| `ruler` | công thức (3) |
| `off_integer_line`, `off_integer_line'` | các đường y ∈ ℤ |

## Quan hệ

Phụ thuộc: [RC-0000001](../RC-0000001/README.md), [RC-0000002](../RC-0000002/README.md), [RC-0000003](../RC-0000003/README.md).

## Kiểm chứng

Xem [verification.txt](verification.txt). Chạy lại: `lake build SlidingTiles.RC0000004`.

## Giới hạn

- Độ lệch được biểu diễn trong `AddCircle (1:ℝ)`, tức ℝ/ℤ.

## Hướng mở rộng

Quy tắc e ↦ −2e cho các hệ có hệ số co khác 1/2.
