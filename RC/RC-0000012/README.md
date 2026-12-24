# RC-0000012. Quy ước của Bandt: đúng L(q) lân cận

Nguồn: Mục 3, đoạn sau Hệ quả 9 của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University).

## Vấn đề

Nếu bỏ các lân cận chỉ chạm tại một điểm thì còn bao nhiêu lân cận trong?

## Khẳng định

- Lân cận chỉ còn phụ thuộc độ lệch ở đáy, và có đúng L(q) lân cận trong.
- Chỉ có một lân cận ⇔ q | 8.

## Lập luận

Giao qua đáy là đoạn thẳng, mọi giao khác qua đường là một điểm. Mỗi độ lệch ở đáy cho một lân cận riêng.

## Hình thức hóa

Mã nguồn: [`SlidingTiles/RC0000012.lean`](../../SlidingTiles/RC0000012.lean), namespace `SlidingIFS`.

| Định lý Lean | Nội dung |
|---|---|
| `bandt_convention` | phát biểu chính |
| `base_inter`, `base_more` | giao qua đáy là một đoạn |
| `down_single`, `up_single`, `apex_single` | các giao một điểm |

## Quan hệ

Phụ thuộc: [RC-0000001](../RC-0000001/README.md), [RC-0000002](../RC-0000002/README.md), [RC-0000003](../RC-0000003/README.md), [RC-0000004](../RC-0000004/README.md), [RC-0000005](../RC-0000005/README.md), [RC-0000006](../RC-0000006/README.md), [RC-0000007](../RC-0000007/README.md), [RC-0000008](../RC-0000008/README.md), [RC-0000009](../RC-0000009/README.md), [RC-0000010](../RC-0000010/README.md), [RC-0000011](../RC-0000011/README.md).

## Kiểm chứng

Xem [verification.txt](verification.txt). Chạy lại: `lake build SlidingTiles.RC0000012`.

## Giới hạn

- "Nhiều hơn một điểm chung" được dùng đúng như câu chữ của bài.

## Hướng mở rộng

Quy ước này cho các ô có biên phân dạng.
