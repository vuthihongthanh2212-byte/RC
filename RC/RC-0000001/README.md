# RC-0000001. Tam giác trượt: attractor, dải, đỉnh, đáy và tính hữu hạn kiểu

Nguồn: Mục 1, công thức (2), sự kiện (i) và (iii) của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University).

## Vấn đề

Bốn ánh xạ affine f₁,…,f₄ phụ thuộc tham số thực α có xác định một ô K_α duy nhất không, ô đó nằm ở đâu, và khi nào nó hữu hạn kiểu?

## Khẳng định

- Với mọi α thực, tồn tại duy nhất tập compact khác rỗng K_α bất biến qua f₁,…,f₄.
- K_α nằm trong dải −1 ≤ y ≤ 0, chạm y = 0 chỉ tại đỉnh (2α/3, 0), chạm y = −1 đúng tại đáy [0,1] × {−1}.
- Tập phép lân cận hữu hạn khi và chỉ khi α hữu tỉ.

## Lập luận

Định lý điểm bất động Banach trên không gian Hausdorff cho sự tồn tại. Lưới mẫu số 6q cho chiều hữu tỉ, một quỹ đạo đơn ánh các phép đối xứng cho chiều vô tỉ.

## Hình thức hóa

Mã nguồn: [`SlidingTiles/RC0000001.lean`](../../SlidingTiles/RC0000001.lean), namespace `SlidingIFS`.

| Định lý Lean | Nội dung |
|---|---|
| `attractor_exists_unique` | tồn tại và duy nhất của K_α |
| `vertical_projection`, `top_fiber`, `bottom_fiber` | sự kiện (i) |
| `finite_type_iff_rational` | sự kiện (iii) |

## Quan hệ

Không phụ thuộc RC nào khác.

Kế thừa từ [RC-000005-RIS-M0](https://github.com/vuthihongthanh2212-byte/RC-000005-RIS-M0), commit `80805b4`.

## Kiểm chứng

Xem [verification.txt](verification.txt). Chạy lại: `lake build SlidingTiles.RC0000001`.

## Giới hạn

- Tệp Lean này không viết mới: chép nguyên văn từ kho RC-000005-RIS-M0 (commit 80805b4), chỉ đổi tên tệp.
- `Neighbors` ở đây gồm cả ánh xạ đồng nhất; định nghĩa đúng như bài báo (u₁ ≠ v₁) nằm ở RC-0000010.

## Hướng mở rộng

Làm tương tự cho họ β tự do, không buộc β = −α/3.

## Tác giả và bản quyền

Mã Lean của RC này lấy từ kho [RC-000005-RIS-M0](https://github.com/vuthihongthanh2212-byte/RC-000005-RIS-M0): bản quyền © 2026 Dr.rer.nat Duymt và F-Group. F-Group gồm có: TS. Vũ Thị Hồng Thanh, Dr.rer.nat Duymt, TS. Nguyễn Việt Hùng.

Giấy phép: [Apache 2.0](../../LICENSE).
