# RC-0000009. Số lân cận trong ν(α) (Định lý 8, Hệ quả 9, Bảng 1)

Nguồn: Định lý 8, Hệ quả 9, Bảng 1 và đoạn về mẫu số nguyên tố của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University).

## Vấn đề

K_α có bao nhiêu lân cận trong?

## Khẳng định

- ν(α) = 2L(q) − 1 nếu k ≤ 3 và 2L(q) − 2 nếu k ≥ 4, không phụ thuộc p; α vô tỉ cho vô hạn lân cận.
- ν(p/q) = 1 ⇔ q | 8; q ≤ 2^{L(q)+2}; với mỗi C chỉ hữu hạn q có ν ≤ C.
- Cả 15 cột của Bảng 1 đều đúng.
- m > 3 nguyên tố: ν(p/m) đạt cực đại 2m − 3 ⇔ −2 là căn nguyên thủy modulo m.

## Lập luận

Đếm các cặp ở Mệnh đề 6 bằng quỹ đạo ở Bổ đề 7.

## Hình thức hóa

Mã nguồn: [`SlidingTiles/RC0000009.lean`](../../SlidingTiles/RC0000009.lean), namespace `SlidingIFS`.

| Định lý Lean | Nội dung |
|---|---|
| `theorem_8`, `theorem_8_irrational` | Định lý 8 |
| `corollary_9_i`, `corollary_9_ii`, `corollary_9_finite` | Hệ quả 9 |
| `table_1`, `intro_values` | Bảng 1 và các giá trị ở phần mở đầu |
| `prime_denominator` | mẫu số nguyên tố |

## Quan hệ

Phụ thuộc: [RC-0000001](../RC-0000001/README.md), [RC-0000002](../RC-0000002/README.md), [RC-0000003](../RC-0000003/README.md), [RC-0000004](../RC-0000004/README.md), [RC-0000005](../RC-0000005/README.md), [RC-0000006](../RC-0000006/README.md), [RC-0000007](../RC-0000007/README.md), [RC-0000008](../RC-0000008/README.md).

## Kiểm chứng

Xem [verification.txt](verification.txt). Chạy lại: `lake build SlidingTiles.RC0000009`.

## Giới hạn

- Hệ quả 9 (ii) viết dạng tương đương không có logarit.
- Kết quả có điều kiện của Hooley (giả thuyết Riemann suy rộng) không được hình thức hóa.

## Hướng mở rộng

Có vô hạn số nguyên tố m với ν(1/m) = 2m − 3 không? (giả thuyết Artin)
