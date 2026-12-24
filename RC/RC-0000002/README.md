# RC-0000002. Chia một hàng thành hai hàng (Bổ đề 1)

Nguồn: Mục 2, Bổ đề 1 và đoạn về F_n của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University).

## Vấn đề

Khi mọi ô trong một hàng đều được chia bốn, các mảnh sắp xếp thế nào?

## Khẳng định

- {κfᵢ : κ ∈ R, 1 ≤ i ≤ 4} = f₁R ∪ f₂R, nửa trên và nửa dưới của dải.
- Tập F_n mọi mảnh mức n là hợp rời của các hàng.
- Mỗi mảnh xác định duy nhất phần tử của Γ_α và từ sinh ra nó.

## Lập luận

Tính tường minh κfᵢ thành f₁ hoặc f₂ hợp với một phần tử của R, rồi quy nạp theo mức.

## Hình thức hóa

Mã nguồn: [`SlidingTiles/RC0000002.lean`](../../SlidingTiles/RC0000002.lean), namespace `SlidingIFS`.

| Định lý Lean | Nội dung |
|---|---|
| `mem_GammaGroup` | Γ_α đúng là nhóm sinh bởi tịnh tiến ℤ² và phép đối xứng điểm |
| `lemma_1`, `lemma_1_heights` | Bổ đề 1 |
| `level_eq_rows`, `rows_unique` | F_n là hợp rời các hàng |
| `level_word_injective` | tính duy nhất của biểu diễn |

## Quan hệ

Phụ thuộc: [RC-0000001](../RC-0000001/README.md).

## Kiểm chứng

Xem [verification.txt](verification.txt). Chạy lại: `lake build SlidingTiles.RC0000002`.

## Giới hạn

- Các hàng được đánh số bằng số nguyên k (hàm `rowMap`) thay cho cặp (m, w) trong bài.

## Hướng mở rộng

Tìm các họ ô khác có cùng tính chất chia hàng.
