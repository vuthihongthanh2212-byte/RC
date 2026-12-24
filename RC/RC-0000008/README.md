# RC-0000008. Quỹ đạo của e₀ và cấp nhân của −2 (Bổ đề 7)

Nguồn: Mục 3, Bổ đề 7 của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University).

## Vấn đề

Quỹ đạo e ↦ −2e bắt đầu từ e₀ = 8α/3 có bao nhiêu điểm?

## Khẳng định

- Với q = 2^k m, m lẻ: quỹ đạo có L(q) = ord_{3m}(−2) + max(k−3, 0) điểm.
- Tiền chu kỳ là s = max(k−3, 0), chu kỳ là P = ord_{3m}(−2).
- α vô tỉ: mọi e_j khác nhau.

## Lập luận

Đưa đẳng thức trên đường tròn về tính chia hết của số nguyên, tách phần 2, phần 3 và phần m.

## Hình thức hóa

Mã nguồn: [`SlidingTiles/RC0000008.lean`](../../SlidingTiles/RC0000008.lean), namespace `SlidingIFS`.

| Định lý Lean | Nội dung |
|---|---|
| `orbit_coincidence` | e_{i+d} = e_i ⇔ i ≥ s và P | d |
| `lemma_7` | Bổ đề 7 |
| `orbit_irrational` | trường hợp vô tỉ |

## Quan hệ

Phụ thuộc: [RC-0000001](../RC-0000001/README.md), [RC-0000002](../RC-0000002/README.md), [RC-0000003](../RC-0000003/README.md), [RC-0000004](../RC-0000004/README.md), [RC-0000005](../RC-0000005/README.md), [RC-0000006](../RC-0000006/README.md), [RC-0000007](../RC-0000007/README.md).

## Kiểm chứng

Xem [verification.txt](verification.txt). Chạy lại: `lake build SlidingTiles.RC0000008`.

## Giới hạn

- q được cho qua cặp (k, m) với m lẻ và p nguyên tố cùng nhau với 2^k m.

## Hướng mở rộng

Độ lớn trung bình của L(q).
