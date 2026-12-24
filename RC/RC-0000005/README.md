# RC-0000005. Khi nào phép chia có tính bắc cầu (Định lý 4)

Nguồn: Mục 2, Định lý 4 của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University).

## Vấn đề

Nhóm đối xứng của lát phẳng đã chia có còn tác động bắc cầu lên các mảnh không?

## Khẳng định

- Phép chia bắc cầu trên mức n khi và chỉ khi mọi đường ở mức đó có cùng độ lệch.
- α = p/q tối giản: bắc cầu trên mọi mức ⇔ q | 4; trên mọi mức n ≥ 2 ⇔ q | 8.
- α vô tỉ: không bắc cầu trên mức n ≥ 1 nào.

## Lập luận

Phép đối xứng đưa hàng thành hàng và giữ độ lệch. Ngược lại, khi các độ lệch bằng nhau thì dựng được phép đối xứng cần tìm.

## Hình thức hóa

Mã nguồn: [`SlidingTiles/RC0000005.lean`](../../SlidingTiles/RC0000005.lean), namespace `SlidingIFS`.

| Định lý Lean | Nội dung |
|---|---|
| `transitive_iff_offsets` | tiêu chuẩn theo độ lệch |
| `theorem_4` | Định lý 4 |

## Quan hệ

Phụ thuộc: [RC-0000001](../RC-0000001/README.md), [RC-0000002](../RC-0000002/README.md), [RC-0000003](../RC-0000003/README.md), [RC-0000004](../RC-0000004/README.md).

## Kiểm chứng

Xem [verification.txt](verification.txt). Chạy lại: `lake build SlidingTiles.RC0000005`.

## Giới hạn

- Tính bắc cầu xét đúng theo định nghĩa của bài: các ánh xạ X ↦ ±X + v.

## Hướng mở rộng

Câu hỏi mở của bài: ô tinh thể nào có phép chia bắc cầu?
