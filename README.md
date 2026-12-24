# Lân cận trong của các ô tinh thể trượt

Bản hình thức hóa Lean 4 của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University), chia thành các Research Capital (RC) đánh số từ RC-0000001.

## Danh sách RC

| RC | Nội dung | Vị trí trong bài | Lean |
|---|---|---|---|
| [RC-0000001](RC/RC-0000001/README.md) | Tam giác trượt: attractor, dải, đỉnh, đáy và tính hữu hạn kiểu | Mục 1, công thức (2), sự kiện (i) và (iii) | [RC0000001.lean](SlidingTiles/RC0000001.lean) |
| [RC-0000002](RC/RC-0000002/README.md) | Chia một hàng thành hai hàng (Bổ đề 1) | Mục 2, Bổ đề 1 và đoạn về F_n | [RC0000002.lean](SlidingTiles/RC0000002.lean) |
| [RC-0000003](RC/RC-0000003/README.md) | K_α lát mặt phẳng theo nhóm p2 với mọi α | Mục 1, sự kiện (ii) | [RC0000003.lean](SlidingTiles/RC0000003.lean) |
| [RC-0000004](RC/RC-0000004/README.md) | Độ lệch của các đường và quy tắc thước kẻ (Bổ đề 2) | Mục 2, Bổ đề 2 và công thức (3) | [RC0000004.lean](SlidingTiles/RC0000004.lean) |
| [RC-0000005](RC/RC-0000005/README.md) | Khi nào phép chia có tính bắc cầu (Định lý 4) | Mục 2, Định lý 4 | [RC0000005.lean](SlidingTiles/RC0000005.lean) |
| [RC-0000006](RC/RC-0000006/README.md) | Lân cận của một mảnh trong được xác định bởi kiểu (Bổ đề 5) | Mục 1, công thức (1); Mục 3, Bổ đề 5 | [RC0000006.lean](SlidingTiles/RC0000006.lean) |
| [RC-0000007](RC/RC-0000007/README.md) | Các kiểu xuất hiện và một lân cận duy nhất (Mệnh đề 3 và 6) | Mệnh đề 3 và Mệnh đề 6 | [RC0000007.lean](SlidingTiles/RC0000007.lean) |
| [RC-0000008](RC/RC-0000008/README.md) | Quỹ đạo của e₀ và cấp nhân của −2 (Bổ đề 7) | Mục 3, Bổ đề 7 | [RC0000008.lean](SlidingTiles/RC0000008.lean) |
| [RC-0000009](RC/RC-0000009/README.md) | Số lân cận trong ν(α) (Định lý 8, Hệ quả 9, Bảng 1) | Định lý 8, Hệ quả 9, Bảng 1 và đoạn về mẫu số nguyên tố | [RC0000009.lean](SlidingTiles/RC0000009.lean) |
| [RC-0000010](RC/RC-0000010/README.md) | Số ánh xạ lân cận (Mệnh đề 10) | Mục 3, Mệnh đề 10 | [RC0000010.lean](SlidingTiles/RC0000010.lean) |
| [RC-0000011](RC/RC-0000011/README.md) | Tần suất của các lân cận trong (Định lý 11) | Mục 3, Định lý 11 | [RC0000011.lean](SlidingTiles/RC0000011.lean) |
| [RC-0000012](RC/RC-0000012/README.md) | Quy ước của Bandt: đúng L(q) lân cận | Mục 3, đoạn sau Hệ quả 9 | [RC0000012.lean](SlidingTiles/RC0000012.lean) |

Mỗi RC có một commit và một git tag cùng tên. Mỗi thư mục `RC/RC-…` gồm `README.md`, `info.yaml` (vấn đề, khẳng định, lập luận, hình thức hóa, nguồn gốc, kiểm chứng, giới hạn, hướng mở rộng) và `verification.txt`.

## Chạy lại

Cần [elan](https://github.com/leanprover/elan). Phiên bản Lean và mathlib đã được cố định trong `lean-toolchain` và `lake-manifest.json`.

```sh
lake exe cache get
lake build
```

Cuối mỗi tệp có lệnh `#print axioms`. Kết quả đúng chỉ gồm `propext`, `Classical.choice`, `Quot.sound`.

## Ngoài phạm vi

- Hình 1–3 và nhận xét có điều kiện của Hooley về căn nguyên thủy.
- Phép kiểm tra bằng máy tính của bài với mọi q ≤ 48. Định lý 8 đã được chứng minh cho mọi q nên không cần đến nó.
- Định lý 2 của Bandt cho ô tổng quát; ở đây công thức (1) được chứng minh cho họ K_α.

## Tình trạng

Lean kiểm chứng các chứng minh. Việc phát biểu Lean khớp với câu chữ của bài báo vẫn cần tác giả đọc và xác nhận.

## Giấy phép

Kho dùng giấy phép [Apache 2.0](LICENSE). Bản quyền © 2026 Mai Thế Duy.

Riêng mã Lean của [RC-0000001](RC/RC-0000001/README.md), lấy từ kho [RC-000005-RIS-M0](https://github.com/vuthihongthanh2212-byte/RC-000005-RIS-M0): bản quyền © 2026 Dr.rer.nat Duymt và F-Group. F-Group gồm có: TS. Vũ Thị Hồng Thanh, Dr.rer.nat Duymt, TS. Nguyễn Việt Hùng.

Giấy phép áp dụng cho cả 12 RC, kể cả các phiên bản tại tag RC-0000001 đến RC-0000012, được gắn trước khi tệp `LICENSE` được thêm vào kho.
