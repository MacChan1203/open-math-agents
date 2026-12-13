import OMAReductions.R_mse_5099977_R2

-- Credit: @MacChan1203
-- The least admissible k in each trial fits in a byte. A row is a
-- little-endian base-256 integer, with one byte per consecutive n.
-- The last row includes 2049 as padding. Every byte, bound and prime
-- is checked by reduction in the kernel, independently of the search.

namespace PrimePairTable

def Valid (a c : ℕ) : Prop :=
  ∀ i : Fin 32,
    let n := a + i.val
    let k := c / 256 ^ i.val % 256
    1 ≤ k ∧ k ≤ n ∧ k ≤ 176 ∧ (n+k).Prime ∧ (n*k+1).Prime

theorem extract {a c : ℕ} (h : Valid a c) (i : Fin 32) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ a+i.val ∧ k ≤ 176 ∧
      (a+i.val+k).Prime ∧ ((a+i.val)*k+1).Prime :=
  ⟨c / 256 ^ i.val % 256, h i⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row00 : Valid 2 4542632848179683090306426047245073372963835322408901686466011476581444289025 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row01 : Valid 34 909995391256373586909338670470244367694453923418008039149982976903246578179 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row02 : Valid 66 1811032126193693253635574571618121554382800472253705149460274662840722195457 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row03 : Valid 98 3634432046406351698551059596283843793793931887260645588184551759954506220037 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row04 : Valid 130 2736984381961710667786891434247123653138833595804394902392270867615132747265 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row05 : Valid 162 1811032072063175335899671838644964046282761142735388414438075785294841447425 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row06 : Valid 194 3624038016408068977335722933569718599801762476180961448776460533093877485573 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row07 : Valid 226 2715740806081846031352775859310211759611012868630241035158757805489112815617 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row08 : Valid 258 10002162833754380394649981716964589659519473725220675088004026367893985364485 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row09 : Valid 290 14504172301598769616967540503059819763538079190409574199369883322462920314897 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row10 : Valid 322 6334298647583521156190962776453206423223897576255954901910665462174414474767 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row11 : Valid 354 5450971685528317718646386801864091023266364487031365549771835519380232539149 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row12 : Valid 386 1814745645486042278585093057888621104164929569128979017639705753491163123215 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row13 : Valid 418 3620408076744108505199786921434212133491015224137995327354860388667654996481 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row14 : Valid 450 2726300263359380684007984823917124754259216269416674477796374400616949810699 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row15 : Valid 482 15440560588646793689015918187129769201404525098831196315608844671528525300741 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row16 : Valid 514 938292552963253459051733491473346610225163479825971894424087027596258648091 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row17 : Valid 546 16285043280858233713446893449173111755259565788917314908630107824320682723841 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row18 : Valid 578 1818127069836829382976383749538818263996806827079731229616788270092747871773 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row19 : Valid 610 906406482947057062778707119834480364160848459354801701116596320150476620291 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row20 : Valid 642 1811059733207876745793453048689710531298511136041388722638982020868073525249 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row21 : Valid 674 6373059449028415796465638747359474961149631668518836090520521615551401892361 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row22 : Valid 706 2726300370777101885732833905559880158539215901270225373483407166947402523669 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row23 : Valid 738 18998948464622272220563103232313403254691039117866659040259403199505380869121 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row24 : Valid 770 4563918104776415430235249474957586724132614877309529208224553311517546709507 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row25 : Valid 802 2768843382297467807201162323164398973847027460593067712580576454202704073737 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row26 : Valid 834 7271086427970314022363601040862904751936366347132416670089812014974772122135 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row27 : Valid 866 4542674691286510564801788384546477598412688537189744095344752924247052193809 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row28 : Valid 898 3620366826761973208230458203116041730279420722659871630630019709109812004885 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row29 : Valid 930 7291833294431264680252094795030114117298916760723865748497821042502556781079 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row30 : Valid 962 7359042283410502699667308096248411153213294906974305785402079265968604513295 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row31 : Valid 994 2740490469105880261930752424728049322661839488547676346973766646062246858265 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row32 : Valid 1026 1818183576210739604560505272912513676024583563258362616316569016262062310925 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row33 : Valid 1058 913487567279507115736075824565601985894692662393100275942254492843256127527 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row34 : Valid 1090 910147229676121905433679848647184293137806467439951158280895020464561260033 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row35 : Valid 1122 34377681401703222174986280835650339300720322294587744012862875810522431053313 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row36 : Valid 1154 920555225558510688873227394954505767443030134530892573993548371764049283099 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row37 : Valid 1186 33472972940868762559177290731287972973317559231692649536735675590888191233537 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row38 : Valid 1218 4525143878122205593054005976455475794865732610934682927180006797268231062533 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row39 : Valid 1250 9065761335907965010245882893514974564999033829626459574550117282809719752713 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row40 : Valid 1282 2740725183248205495180232114616551619721457285233848737673144025407715345921 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row41 : Valid 1314 7288410622001371437594128673293666480699819037057581277278299113789243851781 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row42 : Valid 1346 42558280101204030860413838922428282100836225668256396418154498343873379765787 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row43 : Valid 1378 6334326255849933742500806309334915815473615895727051040662918742371702215711 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row44 : Valid 1410 2747543838828717706385369231948853518826427159783280827641163749190197910545 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row45 : Valid 1442 4539140564535611848435802578464332310506701633455877979143137395424151669253 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row46 : Valid 1474 8154524305159831131829403873751509910813372091142316277775124304587924113417 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row47 : Valid 1506 7249428964457824905149256001694841895866610944695282842995236158132460651537 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row48 : Valid 1538 12733694430437977127111623757900108932868925554285709932074927389088751487493 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row49 : Valid 1570 3620338950175454511233475744114794798233547895604475783006918261741540018177 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row50 : Valid 1602 13578261292865849560986185333336056609810810651368704058887576102545995793925 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row51 : Valid 1634 909953872519712436209714021951992118428139120008576970477855830204116697603 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row52 : Valid 1666 11761915118753950732108452949734078599229982336130216135754169161745717868033 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row53 : Valid 1698 1818183954921142001765371012807358956548052297359610384867698135354807752193 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row54 : Valid 1730 50689199701936177158610006397748176693194554097306766808426536489891099902475 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row55 : Valid 1762 13666631632000490354078838610551416895384916622970658785399988338130771578383 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row56 : Valid 1794 9991685820409259909904277409700089717840400277048361604595379358213431559709 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row57 : Valid 1826 6341255716172017530031764197073234169077827804860751223056679612886421013549 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row58 : Valid 1858 5430211286001809911542615239176591321370914336042728555957138910009203163669 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row59 : Valid 1890 4542647030381982378836413933729670050731183817430417726485370448249663064617 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row60 : Valid 1922 15415892510626387159257325550073325077519042231351139189048802301282531871241 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row61 : Valid 1954 3623831234042520546239608277081935336535058665767933904455343022722850437153 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row62 : Valid 1986 16285112298321743399083325986093354243945176555809046432051689127572085736961 := by
  unfold Valid
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem row63 : Valid 2018 6401535568126414790778699330370596645505608496372348079884026352422689001493 := by
  unfold Valid
  decide +kernel

set_option maxHeartbeats 1500000 in
theorem rows (t : ℕ) (ht : t < 64) : ∃ c : ℕ, Valid (2+32*t) c := by
  interval_cases t
  · exact ⟨_, row00⟩
  · exact ⟨_, row01⟩
  · exact ⟨_, row02⟩
  · exact ⟨_, row03⟩
  · exact ⟨_, row04⟩
  · exact ⟨_, row05⟩
  · exact ⟨_, row06⟩
  · exact ⟨_, row07⟩
  · exact ⟨_, row08⟩
  · exact ⟨_, row09⟩
  · exact ⟨_, row10⟩
  · exact ⟨_, row11⟩
  · exact ⟨_, row12⟩
  · exact ⟨_, row13⟩
  · exact ⟨_, row14⟩
  · exact ⟨_, row15⟩
  · exact ⟨_, row16⟩
  · exact ⟨_, row17⟩
  · exact ⟨_, row18⟩
  · exact ⟨_, row19⟩
  · exact ⟨_, row20⟩
  · exact ⟨_, row21⟩
  · exact ⟨_, row22⟩
  · exact ⟨_, row23⟩
  · exact ⟨_, row24⟩
  · exact ⟨_, row25⟩
  · exact ⟨_, row26⟩
  · exact ⟨_, row27⟩
  · exact ⟨_, row28⟩
  · exact ⟨_, row29⟩
  · exact ⟨_, row30⟩
  · exact ⟨_, row31⟩
  · exact ⟨_, row32⟩
  · exact ⟨_, row33⟩
  · exact ⟨_, row34⟩
  · exact ⟨_, row35⟩
  · exact ⟨_, row36⟩
  · exact ⟨_, row37⟩
  · exact ⟨_, row38⟩
  · exact ⟨_, row39⟩
  · exact ⟨_, row40⟩
  · exact ⟨_, row41⟩
  · exact ⟨_, row42⟩
  · exact ⟨_, row43⟩
  · exact ⟨_, row44⟩
  · exact ⟨_, row45⟩
  · exact ⟨_, row46⟩
  · exact ⟨_, row47⟩
  · exact ⟨_, row48⟩
  · exact ⟨_, row49⟩
  · exact ⟨_, row50⟩
  · exact ⟨_, row51⟩
  · exact ⟨_, row52⟩
  · exact ⟨_, row53⟩
  · exact ⟨_, row54⟩
  · exact ⟨_, row55⟩
  · exact ⟨_, row56⟩
  · exact ⟨_, row57⟩
  · exact ⟨_, row58⟩
  · exact ⟨_, row59⟩
  · exact ⟨_, row60⟩
  · exact ⟨_, row61⟩
  · exact ⟨_, row62⟩
  · exact ⟨_, row63⟩

end PrimePairTable

theorem OMA.solution : OMA.R_mse_5099977_R2.H1 := by
  intro n hn hn'
  obtain ⟨c, hc⟩ := PrimePairTable.rows ((n-2)/32) (by omega)
  let i : Fin 32 := ⟨(n-2)%32, by omega⟩
  have he : 2+32*((n-2)/32)+i.val = n := by
    change 2+32*((n-2)/32)+(n-2)%32 = n
    omega
  have result := PrimePairTable.extract hc i
  rw [he] at result
  exact result
