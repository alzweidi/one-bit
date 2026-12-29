import OneBit.Kernel

namespace OneBit.Table

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem block0 : Valid 0 11 :=
  from_check 0 11 (by decide +kernel)
private theorem block11 : Valid 11 22 :=
  from_check 11 11 (by decide +kernel)
private theorem block22 : Valid 22 33 :=
  from_check 22 11 (by decide +kernel)
private theorem block33 : Valid 33 45 :=
  from_check 33 12 (by decide +kernel)
private theorem block45 : Valid 45 56 :=
  from_check 45 11 (by decide +kernel)
private theorem block56 : Valid 56 68 :=
  from_check 56 12 (by decide +kernel)
private theorem block68 : Valid 68 79 :=
  from_check 68 11 (by decide +kernel)
private theorem block79 : Valid 79 91 :=
  from_check 79 12 (by decide +kernel)
private theorem block91 : Valid 91 102 :=
  from_check 91 11 (by decide +kernel)
private theorem block102 : Valid 102 113 :=
  from_check 102 11 (by decide +kernel)
private theorem block113 : Valid 113 124 :=
  from_check 113 11 (by decide +kernel)
private theorem block124 : Valid 124 136 :=
  from_check 124 12 (by decide +kernel)
private theorem block136 : Valid 136 147 :=
  from_check 136 11 (by decide +kernel)
private theorem block147 : Valid 147 159 :=
  from_check 147 12 (by decide +kernel)
private theorem block159 : Valid 159 170 :=
  from_check 159 11 (by decide +kernel)
private theorem block170 : Valid 170 182 :=
  from_check 170 12 (by decide +kernel)
private theorem block182 : Valid 182 193 :=
  from_check 182 11 (by decide +kernel)
private theorem block193 : Valid 193 204 :=
  from_check 193 11 (by decide +kernel)
private theorem block204 : Valid 204 215 :=
  from_check 204 11 (by decide +kernel)
private theorem block215 : Valid 215 227 :=
  from_check 215 12 (by decide +kernel)
private theorem block227 : Valid 227 238 :=
  from_check 227 11 (by decide +kernel)
private theorem block238 : Valid 238 250 :=
  from_check 238 12 (by decide +kernel)
private theorem block250 : Valid 250 261 :=
  from_check 250 11 (by decide +kernel)
private theorem block261 : Valid 261 273 :=
  from_check 261 12 (by decide +kernel)
private theorem block273 : Valid 273 284 :=
  from_check 273 11 (by decide +kernel)
private theorem block284 : Valid 284 295 :=
  from_check 284 11 (by decide +kernel)
private theorem block295 : Valid 295 306 :=
  from_check 295 11 (by decide +kernel)
private theorem block306 : Valid 306 318 :=
  from_check 306 12 (by decide +kernel)
private theorem block318 : Valid 318 329 :=
  from_check 318 11 (by decide +kernel)
private theorem block329 : Valid 329 341 :=
  from_check 329 12 (by decide +kernel)
private theorem block341 : Valid 341 352 :=
  from_check 341 11 (by decide +kernel)
private theorem block352 : Valid 352 364 :=
  from_check 352 12 (by decide +kernel)
private theorem block364 : Valid 364 375 :=
  from_check 364 11 (by decide +kernel)
private theorem block375 : Valid 375 386 :=
  from_check 375 11 (by decide +kernel)
private theorem block386 : Valid 386 397 :=
  from_check 386 11 (by decide +kernel)
private theorem block397 : Valid 397 409 :=
  from_check 397 12 (by decide +kernel)
private theorem block409 : Valid 409 420 :=
  from_check 409 11 (by decide +kernel)
private theorem block420 : Valid 420 432 :=
  from_check 420 12 (by decide +kernel)
private theorem block432 : Valid 432 443 :=
  from_check 432 11 (by decide +kernel)
private theorem block443 : Valid 443 455 :=
  from_check 443 12 (by decide +kernel)
private theorem block455 : Valid 455 466 :=
  from_check 455 11 (by decide +kernel)
private theorem block466 : Valid 466 477 :=
  from_check 466 11 (by decide +kernel)
private theorem block477 : Valid 477 488 :=
  from_check 477 11 (by decide +kernel)
private theorem block488 : Valid 488 500 :=
  from_check 488 12 (by decide +kernel)
private theorem block500 : Valid 500 511 :=
  from_check 500 11 (by decide +kernel)
private theorem block511 : Valid 511 523 :=
  from_check 511 12 (by decide +kernel)
private theorem block523 : Valid 523 534 :=
  from_check 523 11 (by decide +kernel)
private theorem block534 : Valid 534 546 :=
  from_check 534 12 (by decide +kernel)
private theorem block546 : Valid 546 557 :=
  from_check 546 11 (by decide +kernel)
private theorem block557 : Valid 557 568 :=
  from_check 557 11 (by decide +kernel)
private theorem block568 : Valid 568 579 :=
  from_check 568 11 (by decide +kernel)
private theorem block579 : Valid 579 591 :=
  from_check 579 12 (by decide +kernel)
private theorem block591 : Valid 591 602 :=
  from_check 591 11 (by decide +kernel)
private theorem block602 : Valid 602 614 :=
  from_check 602 12 (by decide +kernel)
private theorem block614 : Valid 614 625 :=
  from_check 614 11 (by decide +kernel)
private theorem block625 : Valid 625 637 :=
  from_check 625 12 (by decide +kernel)
private theorem block637 : Valid 637 648 :=
  from_check 637 11 (by decide +kernel)
private theorem block648 : Valid 648 660 :=
  from_check 648 12 (by decide +kernel)
private theorem block660 : Valid 660 671 :=
  from_check 660 11 (by decide +kernel)
private theorem block671 : Valid 671 683 :=
  from_check 671 12 (by decide +kernel)
private theorem block683 : Valid 683 694 :=
  from_check 683 11 (by decide +kernel)
private theorem block694 : Valid 694 706 :=
  from_check 694 12 (by decide +kernel)
private theorem block706 : Valid 706 717 :=
  from_check 706 11 (by decide +kernel)
private theorem block717 : Valid 717 729 :=
  from_check 717 12 (by decide +kernel)
private theorem block729 : Valid 729 740 :=
  from_check 729 11 (by decide +kernel)
private theorem block740 : Valid 740 751 :=
  from_check 740 11 (by decide +kernel)
private theorem block751 : Valid 751 762 :=
  from_check 751 11 (by decide +kernel)
private theorem block762 : Valid 762 774 :=
  from_check 762 12 (by decide +kernel)
private theorem block774 : Valid 774 785 :=
  from_check 774 11 (by decide +kernel)
private theorem block785 : Valid 785 797 :=
  from_check 785 12 (by decide +kernel)
private theorem block797 : Valid 797 808 :=
  from_check 797 11 (by decide +kernel)
private theorem block808 : Valid 808 820 :=
  from_check 808 12 (by decide +kernel)
private theorem block820 : Valid 820 831 :=
  from_check 820 11 (by decide +kernel)
private theorem block831 : Valid 831 842 :=
  from_check 831 11 (by decide +kernel)
private theorem block842 : Valid 842 853 :=
  from_check 842 11 (by decide +kernel)
private theorem block853 : Valid 853 865 :=
  from_check 853 12 (by decide +kernel)
private theorem block865 : Valid 865 876 :=
  from_check 865 11 (by decide +kernel)
private theorem block876 : Valid 876 888 :=
  from_check 876 12 (by decide +kernel)
private theorem block888 : Valid 888 899 :=
  from_check 888 11 (by decide +kernel)
private theorem block899 : Valid 899 911 :=
  from_check 899 12 (by decide +kernel)
private theorem block911 : Valid 911 922 :=
  from_check 911 11 (by decide +kernel)
private theorem block922 : Valid 922 933 :=
  from_check 922 11 (by decide +kernel)
private theorem block933 : Valid 933 944 :=
  from_check 933 11 (by decide +kernel)
private theorem block944 : Valid 944 956 :=
  from_check 944 12 (by decide +kernel)
private theorem block956 : Valid 956 967 :=
  from_check 956 11 (by decide +kernel)
private theorem block967 : Valid 967 979 :=
  from_check 967 12 (by decide +kernel)
private theorem block979 : Valid 979 990 :=
  from_check 979 11 (by decide +kernel)
private theorem block990 : Valid 990 1002 :=
  from_check 990 12 (by decide +kernel)
private theorem block1002 : Valid 1002 1013 :=
  from_check 1002 11 (by decide +kernel)
private theorem block1013 : Valid 1013 1024 :=
  from_check 1013 11 (by decide +kernel)
private theorem block1024 : Valid 1024 1035 :=
  from_check 1024 11 (by decide +kernel)
private theorem block1035 : Valid 1035 1047 :=
  from_check 1035 12 (by decide +kernel)
private theorem block1047 : Valid 1047 1058 :=
  from_check 1047 11 (by decide +kernel)
private theorem block1058 : Valid 1058 1070 :=
  from_check 1058 12 (by decide +kernel)
private theorem block1070 : Valid 1070 1081 :=
  from_check 1070 11 (by decide +kernel)
private theorem block1081 : Valid 1081 1093 :=
  from_check 1081 12 (by decide +kernel)
private theorem block1093 : Valid 1093 1104 :=
  from_check 1093 11 (by decide +kernel)
private theorem block1104 : Valid 1104 1115 :=
  from_check 1104 11 (by decide +kernel)
private theorem block1115 : Valid 1115 1126 :=
  from_check 1115 11 (by decide +kernel)
private theorem block1126 : Valid 1126 1138 :=
  from_check 1126 12 (by decide +kernel)
private theorem block1138 : Valid 1138 1149 :=
  from_check 1138 11 (by decide +kernel)
private theorem block1149 : Valid 1149 1161 :=
  from_check 1149 12 (by decide +kernel)
private theorem block1161 : Valid 1161 1172 :=
  from_check 1161 11 (by decide +kernel)
private theorem block1172 : Valid 1172 1184 :=
  from_check 1172 12 (by decide +kernel)
private theorem block1184 : Valid 1184 1195 :=
  from_check 1184 11 (by decide +kernel)
private theorem block1195 : Valid 1195 1206 :=
  from_check 1195 11 (by decide +kernel)
private theorem block1206 : Valid 1206 1217 :=
  from_check 1206 11 (by decide +kernel)
private theorem block1217 : Valid 1217 1229 :=
  from_check 1217 12 (by decide +kernel)
private theorem block1229 : Valid 1229 1240 :=
  from_check 1229 11 (by decide +kernel)
private theorem block1240 : Valid 1240 1252 :=
  from_check 1240 12 (by decide +kernel)
private theorem block1252 : Valid 1252 1263 :=
  from_check 1252 11 (by decide +kernel)
private theorem block1263 : Valid 1263 1275 :=
  from_check 1263 12 (by decide +kernel)
private theorem block1275 : Valid 1275 1286 :=
  from_check 1275 11 (by decide +kernel)
private theorem block1286 : Valid 1286 1297 :=
  from_check 1286 11 (by decide +kernel)
private theorem block1297 : Valid 1297 1308 :=
  from_check 1297 11 (by decide +kernel)
private theorem block1308 : Valid 1308 1320 :=
  from_check 1308 12 (by decide +kernel)
private theorem block1320 : Valid 1320 1331 :=
  from_check 1320 11 (by decide +kernel)
private theorem block1331 : Valid 1331 1343 :=
  from_check 1331 12 (by decide +kernel)
private theorem block1343 : Valid 1343 1354 :=
  from_check 1343 11 (by decide +kernel)
private theorem block1354 : Valid 1354 1366 :=
  from_check 1354 12 (by decide +kernel)
private theorem block1366 : Valid 1366 1377 :=
  from_check 1366 11 (by decide +kernel)
private theorem block1377 : Valid 1377 1389 :=
  from_check 1377 12 (by decide +kernel)
private theorem block1389 : Valid 1389 1400 :=
  from_check 1389 11 (by decide +kernel)
private theorem block1400 : Valid 1400 1412 :=
  from_check 1400 12 (by decide +kernel)
private theorem block1412 : Valid 1412 1423 :=
  from_check 1412 11 (by decide +kernel)
private theorem block1423 : Valid 1423 1435 :=
  from_check 1423 12 (by decide +kernel)
private theorem block1435 : Valid 1435 1446 :=
  from_check 1435 11 (by decide +kernel)
private theorem block1446 : Valid 1446 1458 :=
  from_check 1446 12 (by decide +kernel)

theorem checked : Valid 0 size :=
  (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows block0 block11) (joinRows block22 block33)) (joinRows (joinRows block45 block56) (joinRows block68 block79))) (joinRows (joinRows (joinRows block91 block102) (joinRows block113 block124)) (joinRows (joinRows block136 block147) (joinRows block159 block170)))) (joinRows (joinRows (joinRows (joinRows block182 block193) (joinRows block204 block215)) (joinRows (joinRows block227 block238) (joinRows block250 block261))) (joinRows (joinRows (joinRows block273 block284) (joinRows block295 block306)) (joinRows (joinRows block318 block329) (joinRows block341 block352))))) (joinRows (joinRows (joinRows (joinRows (joinRows block364 block375) (joinRows block386 block397)) (joinRows (joinRows block409 block420) (joinRows block432 block443))) (joinRows (joinRows (joinRows block455 block466) (joinRows block477 block488)) (joinRows (joinRows block500 block511) (joinRows block523 block534)))) (joinRows (joinRows (joinRows (joinRows block546 block557) (joinRows block568 block579)) (joinRows (joinRows block591 block602) (joinRows block614 block625))) (joinRows (joinRows (joinRows block637 block648) (joinRows block660 block671)) (joinRows (joinRows block683 block694) (joinRows block706 block717)))))) (joinRows (joinRows (joinRows (joinRows (joinRows (joinRows block729 block740) (joinRows block751 block762)) (joinRows (joinRows block774 block785) (joinRows block797 block808))) (joinRows (joinRows (joinRows block820 block831) (joinRows block842 block853)) (joinRows (joinRows block865 block876) (joinRows block888 block899)))) (joinRows (joinRows (joinRows (joinRows block911 block922) (joinRows block933 block944)) (joinRows (joinRows block956 block967) (joinRows block979 block990))) (joinRows (joinRows (joinRows block1002 block1013) (joinRows block1024 block1035)) (joinRows (joinRows block1047 block1058) (joinRows block1070 block1081))))) (joinRows (joinRows (joinRows (joinRows (joinRows block1093 block1104) (joinRows block1115 block1126)) (joinRows (joinRows block1138 block1149) (joinRows block1161 block1172))) (joinRows (joinRows (joinRows block1184 block1195) (joinRows block1206 block1217)) (joinRows (joinRows block1229 block1240) (joinRows block1252 block1263)))) (joinRows (joinRows (joinRows (joinRows block1275 block1286) (joinRows block1297 block1308)) (joinRows (joinRows block1320 block1331) (joinRows block1343 block1354))) (joinRows (joinRows (joinRows block1366 block1377) (joinRows block1389 block1400)) (joinRows (joinRows block1412 block1423) (joinRows block1435 block1446)))))))

end OneBit.Table
