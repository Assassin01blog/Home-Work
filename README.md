# Home-Work
# Kequirements
- С++17
## Run
- `./solution --impl hash in.txt out.txt`
- `./solution --impl bst in.txt out.txt`
- `./solution --impl tree in.txt out.txt`
- `./solution --impl hash --hash h31 in.txt out.txt`
- `./solution --impl hash --hash h31seed:777 in.txt out.txt`
- `./solution --impl hash --hash randpoly:1234567890123456789 in.txt out.txt`
- in.txt — входной файл
- out.txt — файл, куда будет записан результат
- --impl hash — тип работы при помощи хеш-таблицы
- --impl bst — тип работы при помощи бинарного дерева
- --impl tree — тип работы при помощи Красно-чёрного дерева
- --hash h31 — подвид работы хэшфункции с стартовым значением нуль и основанием 31
- --hash h31seed:777 — подвид работы хэшфункции с сидом для стартового значения и основанием 31
- --hash randpoly:1234567890123456789 — подвид работы хэшфункции с основанием 1234567890123456789
### Example
- `./solution --impl hash in.txt out.txt`
