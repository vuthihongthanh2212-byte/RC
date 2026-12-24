# RC-0000003. K_α lát mặt phẳng theo nhóm p2 với mọi α

Nguồn: Mục 1, sự kiện (ii) của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University).

## Vấn đề

Các ô g(K_α), g ∈ Γ_α, có phủ kín mặt phẳng mà không chồng nhau không?

## Khẳng định

- Với mọi α thực, các ô g(K_α) phủ mặt phẳng và hai ô khác nhau có phần trong rời nhau.
- K_α là bao đóng của phần trong của nó.
- Một mảnh không chạm phần trong của mảnh khác cùng mức.

## Lập luận

Phủ: các mảnh mức cao trù mật và họ ô hữu hạn địa phương. Không chồng: gần điểm (1/2, −1) chỉ có một ô phủ, và bức tranh đó lặp lại ở mọi nơi, mọi mức.

## Hình thức hóa

Mã nguồn: [`SlidingTiles/RC0000003.lean`](../../SlidingTiles/RC0000003.lean), namespace `SlidingIFS`.

| Định lý Lean | Nội dung |
|---|---|
| `tiling` | sự kiện (ii) |
| `K_interior_nonempty`, `K_regular` | K_α là ô theo nghĩa thông thường |
| `level_interior_disjoint`, `gam_eq_id` | các mảnh không chồng nhau |

## Quan hệ

Phụ thuộc: [RC-0000001](../RC-0000001/README.md), [RC-0000002](../RC-0000002/README.md).

## Kiểm chứng

Xem [verification.txt](verification.txt). Chạy lại: `lake build SlidingTiles.RC0000003`.

## Giới hạn

- Bài báo trích sự kiện này từ bản thảo [4]. Chứng minh ở đây là chứng minh độc lập, không phải bản chuyển của [4].
- Không khẳng định biên có độ đo không.

## Hướng mở rộng

Chứng minh K_α đồng phôi với đĩa đóng cho những α nào.
