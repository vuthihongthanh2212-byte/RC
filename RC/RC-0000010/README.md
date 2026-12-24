# RC-0000010. Số ánh xạ lân cận (Mệnh đề 10)

Nguồn: Mục 3, Mệnh đề 10 của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University).

## Vấn đề

Khi |α| < 1/2, K_α có bao nhiêu ánh xạ lân cận?

## Khẳng định

- q là lũy thừa của 2 và 3 | p: có 4L(q) + 8 ánh xạ lân cận.
- Trường hợp còn lại: có 4L(q) + 4, và mỗi mảnh trong có đúng tám lân cận.
- α = 0, 1/8, 1/4, 1/3, 3/8, 2/5 cho 12, 8, 8, 16, 12, 20.

## Lập luận

Miền Q chặn các lân cận cùng hàng còn bốn. Mỗi độ lệch khác 0 cho bốn ánh xạ, độ lệch 0 cho tám.

## Hình thức hóa

Mã nguồn: [`SlidingTiles/RC0000010.lean`](../../SlidingTiles/RC0000010.lean), namespace `SlidingIFS`.

| Định lý Lean | Nội dung |
|---|---|
| `proposition_10` | Mệnh đề 10 |
| `neighbor_map_values` | sáu giá trị số |
| `K_subset_Q`, `K_subset_Q'` | miền chặn Q |
| `neighborMaps_eq` | mọi ánh xạ lân cận đều xuất hiện quanh mảnh trong |

## Quan hệ

Phụ thuộc: [RC-0000001](../RC-0000001/README.md), [RC-0000002](../RC-0000002/README.md), [RC-0000003](../RC-0000003/README.md), [RC-0000004](../RC-0000004/README.md), [RC-0000005](../RC-0000005/README.md), [RC-0000006](../RC-0000006/README.md), [RC-0000007](../RC-0000007/README.md), [RC-0000008](../RC-0000008/README.md), [RC-0000009](../RC-0000009/README.md).

## Kiểm chứng

Xem [verification.txt](verification.txt). Chạy lại: `lake build SlidingTiles.RC0000010`.

## Giới hạn

- Chỉ xét |α| < 1/2, như trong bài.

## Hướng mở rộng

Công thức cho |α| ≥ 1/2.
