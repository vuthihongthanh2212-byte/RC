# RC-0000006. Lân cận của một mảnh trong được xác định bởi kiểu (Bổ đề 5)

Nguồn: Mục 1, công thức (1); Mục 3, Bổ đề 5 của bài báo Mai The Duy, "Interior neighborhoods of sliding crystallographic tiles" (bản thảo, 9 trang, FPT University).

## Vấn đề

Một mảnh nằm trong int K_α có đúng những lân cận nào?

## Khẳng định

- N_{vw} = N_w với mọi từ v và mọi mảnh trong K_w.
- Lân cận của mảnh kiểu (a, b) là danh sách tường minh trong Bổ đề 5.

## Lập luận

Mọi mảnh chạm mảnh trong đều thuộc K_α nhờ RC-0000003. Chỉ hàng của mảnh và hai hàng kề có thể chạm nó.

## Hình thức hóa

Mã nguồn: [`SlidingTiles/RC0000006.lean`](../../SlidingTiles/RC0000006.lean), namespace `SlidingIFS`.

| Định lý Lean | Nội dung |
|---|---|
| `formula_1` | công thức (1) |
| `lemma_5` | Bổ đề 5 |
| `meets_down`, `meets_up`, `meets_base`, `meets_apex` | điều kiện giao tường minh |
| `level_iff_coset` | ba lớp kề (4) |

## Quan hệ

Phụ thuộc: [RC-0000001](../RC-0000001/README.md), [RC-0000002](../RC-0000002/README.md), [RC-0000003](../RC-0000003/README.md), [RC-0000004](../RC-0000004/README.md), [RC-0000005](../RC-0000005/README.md).

## Kiểm chứng

Xem [verification.txt](verification.txt). Chạy lại: `lake build SlidingTiles.RC0000006`.

## Giới hạn

- Các lân cận cùng hàng được mô tả bằng điều kiện giao, như trong bài; danh sách cụ thể cho |α| < 1/2 ở RC-0000010.

## Hướng mở rộng

Mô tả đầy đủ lân cận cùng hàng khi |α| lớn.
