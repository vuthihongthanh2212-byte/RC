# RC-0000007. Các kiểu xuất hiện và một lân cận duy nhất (Mệnh đề 3 và 6)

Nguồn: Mệnh đề 3 và Mệnh đề 6 của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University).

## Vấn đề

Những kiểu nào thực sự xuất hiện, và khi nào mọi mảnh trong có cùng lân cận?

## Khẳng định

- Hai mảnh trong có cùng lân cận khi và chỉ khi có cùng kiểu.
- Các kiểu xuất hiện đúng là (e₀, e_j) và (e_j, e₀) với j ≥ 1.
- Nếu phép chia bắc cầu trên mọi mức đủ lớn thì mọi mảnh trong có cùng lân cận.

## Lập luận

Quy tắc thước kẻ cho biết các kiểu có thể có. Mọi kiểu đều xuất hiện trong một đĩa nhỏ bất kỳ bên trong K_α.

## Hình thức hóa

Mã nguồn: [`SlidingTiles/RC0000007.lean`](../../SlidingTiles/RC0000007.lean), namespace `SlidingIFS`.

| Định lý Lean | Nội dung |
|---|---|
| `proposition_6` | Mệnh đề 6 |
| `types_occur`, `interior_type` | hai chiều của phần thứ hai |
| `proposition_3` | Mệnh đề 3 |

## Quan hệ

Phụ thuộc: [RC-0000001](../RC-0000001/README.md), [RC-0000002](../RC-0000002/README.md), [RC-0000003](../RC-0000003/README.md), [RC-0000004](../RC-0000004/README.md), [RC-0000005](../RC-0000005/README.md), [RC-0000006](../RC-0000006/README.md).

## Kiểm chứng

Xem [verification.txt](verification.txt). Chạy lại: `lake build SlidingTiles.RC0000007`.

## Giới hạn

- Mệnh đề 3 được chứng minh cho họ K_α, qua độ lệch, thay vì qua lập luận từ (wu)^r của bài.

## Hướng mở rộng

Mệnh đề 3 cho mọi ô tinh thể hữu hạn kiểu.
