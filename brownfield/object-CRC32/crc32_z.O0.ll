; ModuleID = 'crc32_z.c'
source_filename = "crc32_z.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

@crc_table = internal constant [256 x i32] [i32 0, i32 1996959894, i32 -301047508, i32 -1727442502, i32 124634137, i32 1886057615, i32 -379345611, i32 -1637575261, i32 249268274, i32 2044508324, i32 -522852066, i32 -1747789432, i32 162941995, i32 2125561021, i32 -407360249, i32 -1866523247, i32 498536548, i32 1789927666, i32 -205950648, i32 -2067906082, i32 450548861, i32 1843258603, i32 -187386543, i32 -2083289657, i32 325883990, i32 1684777152, i32 -43845254, i32 -1973040660, i32 335633487, i32 1661365465, i32 -99664541, i32 -1928851979, i32 997073096, i32 1281953886, i32 -715111964, i32 -1570279054, i32 1006888145, i32 1258607687, i32 -770865667, i32 -1526024853, i32 901097722, i32 1119000684, i32 -608450090, i32 -1396901568, i32 853044451, i32 1172266101, i32 -589951537, i32 -1412350631, i32 651767980, i32 1373503546, i32 -925412992, i32 -1076862698, i32 565507253, i32 1454621731, i32 -809855591, i32 -1195530993, i32 671266974, i32 1594198024, i32 -972236366, i32 -1324619484, i32 795835527, i32 1483230225, i32 -1050600021, i32 -1234817731, i32 1994146192, i32 31158534, i32 -1731059524, i32 -271249366, i32 1907459465, i32 112637215, i32 -1614814043, i32 -390540237, i32 2013776290, i32 251722036, i32 -1777751922, i32 -519137256, i32 2137656763, i32 141376813, i32 -1855689577, i32 -429695999, i32 1802195444, i32 476864866, i32 -2056965928, i32 -228458418, i32 1812370925, i32 453092731, i32 -2113342271, i32 -183516073, i32 1706088902, i32 314042704, i32 -1950435094, i32 -54949764, i32 1658658271, i32 366619977, i32 -1932296973, i32 -69972891, i32 1303535960, i32 984961486, i32 -1547960204, i32 -725929758, i32 1256170817, i32 1037604311, i32 -1529756563, i32 -740887301, i32 1131014506, i32 879679996, i32 -1385723834, i32 -631195440, i32 1141124467, i32 855842277, i32 -1442165665, i32 -586318647, i32 1342533948, i32 654459306, i32 -1106571248, i32 -921952122, i32 1466479909, i32 544179635, i32 -1184443383, i32 -832445281, i32 1591671054, i32 702138776, i32 -1328506846, i32 -942167884, i32 1504918807, i32 783551873, i32 -1212326853, i32 -1061524307, i32 -306674912, i32 -1698712650, i32 62317068, i32 1957810842, i32 -355121351, i32 -1647151185, i32 81470997, i32 1943803523, i32 -480048366, i32 -1805370492, i32 225274430, i32 2053790376, i32 -468791541, i32 -1828061283, i32 167816743, i32 2097651377, i32 -267414716, i32 -2029476910, i32 503444072, i32 1762050814, i32 -144550051, i32 -2140837941, i32 426522225, i32 1852507879, i32 -19653770, i32 -1982649376, i32 282753626, i32 1742555852, i32 -105259153, i32 -1900089351, i32 397917763, i32 1622183637, i32 -690576408, i32 -1580100738, i32 953729732, i32 1340076626, i32 -776247311, i32 -1497606297, i32 1068828381, i32 1219638859, i32 -670225446, i32 -1358292148, i32 906185462, i32 1090812512, i32 -547295293, i32 -1469587627, i32 829329135, i32 1181335161, i32 -882789492, i32 -1134132454, i32 628085408, i32 1382605366, i32 -871598187, i32 -1156888829, i32 570562233, i32 1426400815, i32 -977650754, i32 -1296233688, i32 733239954, i32 1555261956, i32 -1026031705, i32 -1244606671, i32 752459403, i32 1541320221, i32 -1687895376, i32 -328994266, i32 1969922972, i32 40735498, i32 -1677130071, i32 -351390145, i32 1913087877, i32 83908371, i32 -1782625662, i32 -491226604, i32 2075208622, i32 213261112, i32 -1831694693, i32 -438977011, i32 2094854071, i32 198958881, i32 -2032938284, i32 -237706686, i32 1759359992, i32 534414190, i32 -2118248755, i32 -155638181, i32 1873836001, i32 414664567, i32 -2012718362, i32 -15766928, i32 1711684554, i32 285281116, i32 -1889165569, i32 -127750551, i32 1634467795, i32 376229701, i32 -1609899400, i32 -686959890, i32 1308918612, i32 956543938, i32 -1486412191, i32 -799009033, i32 1231636301, i32 1047427035, i32 -1362007478, i32 -640263460, i32 1088359270, i32 936918000, i32 -1447252397, i32 -558129467, i32 1202900863, i32 817233897, i32 -1111625188, i32 -893730166, i32 1404277552, i32 615818150, i32 -1160759803, i32 -841546093, i32 1423857449, i32 601450431, i32 -1285129682, i32 -1000256840, i32 1567103746, i32 711928724, i32 -1274298825, i32 -1022587231, i32 1510334235, i32 755167117], align 4, !dbg !0

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i64 @crc32_z(i64 noundef %crc, ptr noundef %buf, i64 noundef %len) #0 !dbg !19 {
entry:
  %retval = alloca i64, align 8
  %crc.addr = alloca i64, align 8
  %buf.addr = alloca ptr, align 8
  %len.addr = alloca i64, align 8
  store i64 %crc, ptr %crc.addr, align 8
    #dbg_declare(ptr %crc.addr, !31, !DIExpression(), !32)
  store ptr %buf, ptr %buf.addr, align 8
    #dbg_declare(ptr %buf.addr, !33, !DIExpression(), !34)
  store i64 %len, ptr %len.addr, align 8
    #dbg_declare(ptr %len.addr, !35, !DIExpression(), !36)
  %0 = load ptr, ptr %buf.addr, align 8, !dbg !37
  %cmp = icmp eq ptr %0, null, !dbg !39
  br i1 %cmp, label %if.then, label %if.end, !dbg !39

if.then:                                          ; preds = %entry
  store i64 0, ptr %retval, align 8, !dbg !40
  br label %return, !dbg !40

if.end:                                           ; preds = %entry
  %1 = load i64, ptr %crc.addr, align 8, !dbg !41
  %not = xor i64 %1, -1, !dbg !42
  %and = and i64 %not, 4294967295, !dbg !43
  store i64 %and, ptr %crc.addr, align 8, !dbg !44
  br label %while.cond, !dbg !45

while.cond:                                       ; preds = %while.body, %if.end
  %2 = load i64, ptr %len.addr, align 8, !dbg !46
  %cmp1 = icmp uge i64 %2, 8, !dbg !47
  br i1 %cmp1, label %while.body, label %while.end, !dbg !45

while.body:                                       ; preds = %while.cond
  %3 = load i64, ptr %len.addr, align 8, !dbg !48
  %sub = sub i64 %3, 8, !dbg !48
  store i64 %sub, ptr %len.addr, align 8, !dbg !48
  %4 = load i64, ptr %crc.addr, align 8, !dbg !50
  %shr = lshr i64 %4, 8, !dbg !51
  %5 = load i64, ptr %crc.addr, align 8, !dbg !52
  %6 = load ptr, ptr %buf.addr, align 8, !dbg !53
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %6, i32 1, !dbg !53
  store ptr %incdec.ptr, ptr %buf.addr, align 8, !dbg !53
  %7 = load i8, ptr %6, align 1, !dbg !54
  %conv = zext i8 %7 to i64, !dbg !54
  %xor = xor i64 %5, %conv, !dbg !55
  %and2 = and i64 %xor, 255, !dbg !56
  %arrayidx = getelementptr inbounds nuw [256 x i32], ptr @crc_table, i64 0, i64 %and2, !dbg !57
  %8 = load i32, ptr %arrayidx, align 4, !dbg !57
  %conv3 = zext i32 %8 to i64, !dbg !57
  %xor4 = xor i64 %shr, %conv3, !dbg !58
  store i64 %xor4, ptr %crc.addr, align 8, !dbg !59
  %9 = load i64, ptr %crc.addr, align 8, !dbg !60
  %shr5 = lshr i64 %9, 8, !dbg !61
  %10 = load i64, ptr %crc.addr, align 8, !dbg !62
  %11 = load ptr, ptr %buf.addr, align 8, !dbg !63
  %incdec.ptr6 = getelementptr inbounds nuw i8, ptr %11, i32 1, !dbg !63
  store ptr %incdec.ptr6, ptr %buf.addr, align 8, !dbg !63
  %12 = load i8, ptr %11, align 1, !dbg !64
  %conv7 = zext i8 %12 to i64, !dbg !64
  %xor8 = xor i64 %10, %conv7, !dbg !65
  %and9 = and i64 %xor8, 255, !dbg !66
  %arrayidx10 = getelementptr inbounds nuw [256 x i32], ptr @crc_table, i64 0, i64 %and9, !dbg !67
  %13 = load i32, ptr %arrayidx10, align 4, !dbg !67
  %conv11 = zext i32 %13 to i64, !dbg !67
  %xor12 = xor i64 %shr5, %conv11, !dbg !68
  store i64 %xor12, ptr %crc.addr, align 8, !dbg !69
  %14 = load i64, ptr %crc.addr, align 8, !dbg !70
  %shr13 = lshr i64 %14, 8, !dbg !71
  %15 = load i64, ptr %crc.addr, align 8, !dbg !72
  %16 = load ptr, ptr %buf.addr, align 8, !dbg !73
  %incdec.ptr14 = getelementptr inbounds nuw i8, ptr %16, i32 1, !dbg !73
  store ptr %incdec.ptr14, ptr %buf.addr, align 8, !dbg !73
  %17 = load i8, ptr %16, align 1, !dbg !74
  %conv15 = zext i8 %17 to i64, !dbg !74
  %xor16 = xor i64 %15, %conv15, !dbg !75
  %and17 = and i64 %xor16, 255, !dbg !76
  %arrayidx18 = getelementptr inbounds nuw [256 x i32], ptr @crc_table, i64 0, i64 %and17, !dbg !77
  %18 = load i32, ptr %arrayidx18, align 4, !dbg !77
  %conv19 = zext i32 %18 to i64, !dbg !77
  %xor20 = xor i64 %shr13, %conv19, !dbg !78
  store i64 %xor20, ptr %crc.addr, align 8, !dbg !79
  %19 = load i64, ptr %crc.addr, align 8, !dbg !80
  %shr21 = lshr i64 %19, 8, !dbg !81
  %20 = load i64, ptr %crc.addr, align 8, !dbg !82
  %21 = load ptr, ptr %buf.addr, align 8, !dbg !83
  %incdec.ptr22 = getelementptr inbounds nuw i8, ptr %21, i32 1, !dbg !83
  store ptr %incdec.ptr22, ptr %buf.addr, align 8, !dbg !83
  %22 = load i8, ptr %21, align 1, !dbg !84
  %conv23 = zext i8 %22 to i64, !dbg !84
  %xor24 = xor i64 %20, %conv23, !dbg !85
  %and25 = and i64 %xor24, 255, !dbg !86
  %arrayidx26 = getelementptr inbounds nuw [256 x i32], ptr @crc_table, i64 0, i64 %and25, !dbg !87
  %23 = load i32, ptr %arrayidx26, align 4, !dbg !87
  %conv27 = zext i32 %23 to i64, !dbg !87
  %xor28 = xor i64 %shr21, %conv27, !dbg !88
  store i64 %xor28, ptr %crc.addr, align 8, !dbg !89
  %24 = load i64, ptr %crc.addr, align 8, !dbg !90
  %shr29 = lshr i64 %24, 8, !dbg !91
  %25 = load i64, ptr %crc.addr, align 8, !dbg !92
  %26 = load ptr, ptr %buf.addr, align 8, !dbg !93
  %incdec.ptr30 = getelementptr inbounds nuw i8, ptr %26, i32 1, !dbg !93
  store ptr %incdec.ptr30, ptr %buf.addr, align 8, !dbg !93
  %27 = load i8, ptr %26, align 1, !dbg !94
  %conv31 = zext i8 %27 to i64, !dbg !94
  %xor32 = xor i64 %25, %conv31, !dbg !95
  %and33 = and i64 %xor32, 255, !dbg !96
  %arrayidx34 = getelementptr inbounds nuw [256 x i32], ptr @crc_table, i64 0, i64 %and33, !dbg !97
  %28 = load i32, ptr %arrayidx34, align 4, !dbg !97
  %conv35 = zext i32 %28 to i64, !dbg !97
  %xor36 = xor i64 %shr29, %conv35, !dbg !98
  store i64 %xor36, ptr %crc.addr, align 8, !dbg !99
  %29 = load i64, ptr %crc.addr, align 8, !dbg !100
  %shr37 = lshr i64 %29, 8, !dbg !101
  %30 = load i64, ptr %crc.addr, align 8, !dbg !102
  %31 = load ptr, ptr %buf.addr, align 8, !dbg !103
  %incdec.ptr38 = getelementptr inbounds nuw i8, ptr %31, i32 1, !dbg !103
  store ptr %incdec.ptr38, ptr %buf.addr, align 8, !dbg !103
  %32 = load i8, ptr %31, align 1, !dbg !104
  %conv39 = zext i8 %32 to i64, !dbg !104
  %xor40 = xor i64 %30, %conv39, !dbg !105
  %and41 = and i64 %xor40, 255, !dbg !106
  %arrayidx42 = getelementptr inbounds nuw [256 x i32], ptr @crc_table, i64 0, i64 %and41, !dbg !107
  %33 = load i32, ptr %arrayidx42, align 4, !dbg !107
  %conv43 = zext i32 %33 to i64, !dbg !107
  %xor44 = xor i64 %shr37, %conv43, !dbg !108
  store i64 %xor44, ptr %crc.addr, align 8, !dbg !109
  %34 = load i64, ptr %crc.addr, align 8, !dbg !110
  %shr45 = lshr i64 %34, 8, !dbg !111
  %35 = load i64, ptr %crc.addr, align 8, !dbg !112
  %36 = load ptr, ptr %buf.addr, align 8, !dbg !113
  %incdec.ptr46 = getelementptr inbounds nuw i8, ptr %36, i32 1, !dbg !113
  store ptr %incdec.ptr46, ptr %buf.addr, align 8, !dbg !113
  %37 = load i8, ptr %36, align 1, !dbg !114
  %conv47 = zext i8 %37 to i64, !dbg !114
  %xor48 = xor i64 %35, %conv47, !dbg !115
  %and49 = and i64 %xor48, 255, !dbg !116
  %arrayidx50 = getelementptr inbounds nuw [256 x i32], ptr @crc_table, i64 0, i64 %and49, !dbg !117
  %38 = load i32, ptr %arrayidx50, align 4, !dbg !117
  %conv51 = zext i32 %38 to i64, !dbg !117
  %xor52 = xor i64 %shr45, %conv51, !dbg !118
  store i64 %xor52, ptr %crc.addr, align 8, !dbg !119
  %39 = load i64, ptr %crc.addr, align 8, !dbg !120
  %shr53 = lshr i64 %39, 8, !dbg !121
  %40 = load i64, ptr %crc.addr, align 8, !dbg !122
  %41 = load ptr, ptr %buf.addr, align 8, !dbg !123
  %incdec.ptr54 = getelementptr inbounds nuw i8, ptr %41, i32 1, !dbg !123
  store ptr %incdec.ptr54, ptr %buf.addr, align 8, !dbg !123
  %42 = load i8, ptr %41, align 1, !dbg !124
  %conv55 = zext i8 %42 to i64, !dbg !124
  %xor56 = xor i64 %40, %conv55, !dbg !125
  %and57 = and i64 %xor56, 255, !dbg !126
  %arrayidx58 = getelementptr inbounds nuw [256 x i32], ptr @crc_table, i64 0, i64 %and57, !dbg !127
  %43 = load i32, ptr %arrayidx58, align 4, !dbg !127
  %conv59 = zext i32 %43 to i64, !dbg !127
  %xor60 = xor i64 %shr53, %conv59, !dbg !128
  store i64 %xor60, ptr %crc.addr, align 8, !dbg !129
  br label %while.cond, !dbg !45, !llvm.loop !130

while.end:                                        ; preds = %while.cond
  br label %while.cond61, !dbg !133

while.cond61:                                     ; preds = %while.body62, %while.end
  %44 = load i64, ptr %len.addr, align 8, !dbg !134
  %tobool = icmp ne i64 %44, 0, !dbg !133
  br i1 %tobool, label %while.body62, label %while.end71, !dbg !133

while.body62:                                     ; preds = %while.cond61
  %45 = load i64, ptr %len.addr, align 8, !dbg !135
  %dec = add i64 %45, -1, !dbg !135
  store i64 %dec, ptr %len.addr, align 8, !dbg !135
  %46 = load i64, ptr %crc.addr, align 8, !dbg !137
  %shr63 = lshr i64 %46, 8, !dbg !138
  %47 = load i64, ptr %crc.addr, align 8, !dbg !139
  %48 = load ptr, ptr %buf.addr, align 8, !dbg !140
  %incdec.ptr64 = getelementptr inbounds nuw i8, ptr %48, i32 1, !dbg !140
  store ptr %incdec.ptr64, ptr %buf.addr, align 8, !dbg !140
  %49 = load i8, ptr %48, align 1, !dbg !141
  %conv65 = zext i8 %49 to i64, !dbg !141
  %xor66 = xor i64 %47, %conv65, !dbg !142
  %and67 = and i64 %xor66, 255, !dbg !143
  %arrayidx68 = getelementptr inbounds nuw [256 x i32], ptr @crc_table, i64 0, i64 %and67, !dbg !144
  %50 = load i32, ptr %arrayidx68, align 4, !dbg !144
  %conv69 = zext i32 %50 to i64, !dbg !144
  %xor70 = xor i64 %shr63, %conv69, !dbg !145
  store i64 %xor70, ptr %crc.addr, align 8, !dbg !146
  br label %while.cond61, !dbg !133, !llvm.loop !147

while.end71:                                      ; preds = %while.cond61
  %51 = load i64, ptr %crc.addr, align 8, !dbg !149
  %xor72 = xor i64 %51, 4294967295, !dbg !150
  store i64 %xor72, ptr %retval, align 8, !dbg !151
  br label %return, !dbg !151

return:                                           ; preds = %while.end71, %if.then
  %52 = load i64, ptr %retval, align 8, !dbg !152
  ret i64 %52, !dbg !152
}

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }

!llvm.module.flags = !{!11, !12, !13, !14, !15, !16, !17}
!llvm.dbg.cu = !{!2}
!llvm.ident = !{!18}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "crc_table", scope: !2, file: !3, line: 15, type: !5, isLocal: true, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!3 = !DIFile(filename: "crc32_z.c", directory: ".", checksumkind: CSK_MD5, checksum: "cd9adc4a974e4bc68a7222c789a26d80")
!4 = !{!0}
!5 = !DICompositeType(tag: DW_TAG_array_type, baseType: !6, size: 8192, elements: !9)
!6 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !7)
!7 = !DIDerivedType(tag: DW_TAG_typedef, name: "z_crc_t", file: !3, line: 9, baseType: !8)
!8 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!9 = !{!10}
!10 = !DISubrange(count: 256)
!11 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!12 = !{i32 7, !"Dwarf Version", i32 5}
!13 = !{i32 2, !"Debug Info Version", i32 3}
!14 = !{i32 1, !"wchar_size", i32 4}
!15 = !{i32 8, !"PIC Level", i32 2}
!16 = !{i32 7, !"uwtable", i32 1}
!17 = !{i32 7, !"frame-pointer", i32 1}
!18 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!19 = distinct !DISubprogram(name: "crc32_z", scope: !3, file: !3, line: 69, type: !20, scopeLine: 69, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !30)
!20 = !DISubroutineType(types: !21)
!21 = !{!22, !22, !24, !27}
!22 = !DIDerivedType(tag: DW_TAG_typedef, name: "uLong", file: !3, line: 7, baseType: !23)
!23 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!24 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !25, size: 64)
!25 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !26)
!26 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!27 = !DIDerivedType(tag: DW_TAG_typedef, name: "z_size_t", file: !3, line: 8, baseType: !28)
!28 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !29, line: 18, baseType: !23)
!29 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/clang/21/include/__stddef_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "2c44e821a2b1951cde2eb0fb2e656867")
!30 = !{}
!31 = !DILocalVariable(name: "crc", arg: 1, scope: !19, file: !3, line: 69, type: !22)
!32 = !DILocation(line: 69, column: 29, scope: !19)
!33 = !DILocalVariable(name: "buf", arg: 2, scope: !19, file: !3, line: 69, type: !24)
!34 = !DILocation(line: 69, column: 59, scope: !19)
!35 = !DILocalVariable(name: "len", arg: 3, scope: !19, file: !3, line: 69, type: !27)
!36 = !DILocation(line: 69, column: 73, scope: !19)
!37 = !DILocation(line: 71, column: 9, scope: !38)
!38 = distinct !DILexicalBlock(scope: !19, file: !3, line: 71, column: 9)
!39 = !DILocation(line: 71, column: 13, scope: !38)
!40 = !DILocation(line: 71, column: 24, scope: !38)
!41 = !DILocation(line: 75, column: 13, scope: !19)
!42 = !DILocation(line: 75, column: 12, scope: !19)
!43 = !DILocation(line: 75, column: 18, scope: !19)
!44 = !DILocation(line: 75, column: 9, scope: !19)
!45 = !DILocation(line: 78, column: 5, scope: !19)
!46 = !DILocation(line: 78, column: 12, scope: !19)
!47 = !DILocation(line: 78, column: 16, scope: !19)
!48 = !DILocation(line: 79, column: 13, scope: !49)
!49 = distinct !DILexicalBlock(scope: !19, file: !3, line: 78, column: 22)
!50 = !DILocation(line: 80, column: 16, scope: !49)
!51 = !DILocation(line: 80, column: 20, scope: !49)
!52 = !DILocation(line: 80, column: 39, scope: !49)
!53 = !DILocation(line: 80, column: 49, scope: !49)
!54 = !DILocation(line: 80, column: 45, scope: !49)
!55 = !DILocation(line: 80, column: 43, scope: !49)
!56 = !DILocation(line: 80, column: 53, scope: !49)
!57 = !DILocation(line: 80, column: 28, scope: !49)
!58 = !DILocation(line: 80, column: 26, scope: !49)
!59 = !DILocation(line: 80, column: 13, scope: !49)
!60 = !DILocation(line: 81, column: 16, scope: !49)
!61 = !DILocation(line: 81, column: 20, scope: !49)
!62 = !DILocation(line: 81, column: 39, scope: !49)
!63 = !DILocation(line: 81, column: 49, scope: !49)
!64 = !DILocation(line: 81, column: 45, scope: !49)
!65 = !DILocation(line: 81, column: 43, scope: !49)
!66 = !DILocation(line: 81, column: 53, scope: !49)
!67 = !DILocation(line: 81, column: 28, scope: !49)
!68 = !DILocation(line: 81, column: 26, scope: !49)
!69 = !DILocation(line: 81, column: 13, scope: !49)
!70 = !DILocation(line: 82, column: 16, scope: !49)
!71 = !DILocation(line: 82, column: 20, scope: !49)
!72 = !DILocation(line: 82, column: 39, scope: !49)
!73 = !DILocation(line: 82, column: 49, scope: !49)
!74 = !DILocation(line: 82, column: 45, scope: !49)
!75 = !DILocation(line: 82, column: 43, scope: !49)
!76 = !DILocation(line: 82, column: 53, scope: !49)
!77 = !DILocation(line: 82, column: 28, scope: !49)
!78 = !DILocation(line: 82, column: 26, scope: !49)
!79 = !DILocation(line: 82, column: 13, scope: !49)
!80 = !DILocation(line: 83, column: 16, scope: !49)
!81 = !DILocation(line: 83, column: 20, scope: !49)
!82 = !DILocation(line: 83, column: 39, scope: !49)
!83 = !DILocation(line: 83, column: 49, scope: !49)
!84 = !DILocation(line: 83, column: 45, scope: !49)
!85 = !DILocation(line: 83, column: 43, scope: !49)
!86 = !DILocation(line: 83, column: 53, scope: !49)
!87 = !DILocation(line: 83, column: 28, scope: !49)
!88 = !DILocation(line: 83, column: 26, scope: !49)
!89 = !DILocation(line: 83, column: 13, scope: !49)
!90 = !DILocation(line: 84, column: 16, scope: !49)
!91 = !DILocation(line: 84, column: 20, scope: !49)
!92 = !DILocation(line: 84, column: 39, scope: !49)
!93 = !DILocation(line: 84, column: 49, scope: !49)
!94 = !DILocation(line: 84, column: 45, scope: !49)
!95 = !DILocation(line: 84, column: 43, scope: !49)
!96 = !DILocation(line: 84, column: 53, scope: !49)
!97 = !DILocation(line: 84, column: 28, scope: !49)
!98 = !DILocation(line: 84, column: 26, scope: !49)
!99 = !DILocation(line: 84, column: 13, scope: !49)
!100 = !DILocation(line: 85, column: 16, scope: !49)
!101 = !DILocation(line: 85, column: 20, scope: !49)
!102 = !DILocation(line: 85, column: 39, scope: !49)
!103 = !DILocation(line: 85, column: 49, scope: !49)
!104 = !DILocation(line: 85, column: 45, scope: !49)
!105 = !DILocation(line: 85, column: 43, scope: !49)
!106 = !DILocation(line: 85, column: 53, scope: !49)
!107 = !DILocation(line: 85, column: 28, scope: !49)
!108 = !DILocation(line: 85, column: 26, scope: !49)
!109 = !DILocation(line: 85, column: 13, scope: !49)
!110 = !DILocation(line: 86, column: 16, scope: !49)
!111 = !DILocation(line: 86, column: 20, scope: !49)
!112 = !DILocation(line: 86, column: 39, scope: !49)
!113 = !DILocation(line: 86, column: 49, scope: !49)
!114 = !DILocation(line: 86, column: 45, scope: !49)
!115 = !DILocation(line: 86, column: 43, scope: !49)
!116 = !DILocation(line: 86, column: 53, scope: !49)
!117 = !DILocation(line: 86, column: 28, scope: !49)
!118 = !DILocation(line: 86, column: 26, scope: !49)
!119 = !DILocation(line: 86, column: 13, scope: !49)
!120 = !DILocation(line: 87, column: 16, scope: !49)
!121 = !DILocation(line: 87, column: 20, scope: !49)
!122 = !DILocation(line: 87, column: 39, scope: !49)
!123 = !DILocation(line: 87, column: 49, scope: !49)
!124 = !DILocation(line: 87, column: 45, scope: !49)
!125 = !DILocation(line: 87, column: 43, scope: !49)
!126 = !DILocation(line: 87, column: 53, scope: !49)
!127 = !DILocation(line: 87, column: 28, scope: !49)
!128 = !DILocation(line: 87, column: 26, scope: !49)
!129 = !DILocation(line: 87, column: 13, scope: !49)
!130 = distinct !{!130, !45, !131, !132}
!131 = !DILocation(line: 88, column: 5, scope: !19)
!132 = !{!"llvm.loop.mustprogress"}
!133 = !DILocation(line: 89, column: 5, scope: !19)
!134 = !DILocation(line: 89, column: 12, scope: !19)
!135 = !DILocation(line: 90, column: 12, scope: !136)
!136 = distinct !DILexicalBlock(scope: !19, file: !3, line: 89, column: 17)
!137 = !DILocation(line: 91, column: 16, scope: !136)
!138 = !DILocation(line: 91, column: 20, scope: !136)
!139 = !DILocation(line: 91, column: 39, scope: !136)
!140 = !DILocation(line: 91, column: 49, scope: !136)
!141 = !DILocation(line: 91, column: 45, scope: !136)
!142 = !DILocation(line: 91, column: 43, scope: !136)
!143 = !DILocation(line: 91, column: 53, scope: !136)
!144 = !DILocation(line: 91, column: 28, scope: !136)
!145 = !DILocation(line: 91, column: 26, scope: !136)
!146 = !DILocation(line: 91, column: 13, scope: !136)
!147 = distinct !{!147, !133, !148, !132}
!148 = !DILocation(line: 92, column: 5, scope: !19)
!149 = !DILocation(line: 95, column: 12, scope: !19)
!150 = !DILocation(line: 95, column: 16, scope: !19)
!151 = !DILocation(line: 95, column: 5, scope: !19)
!152 = !DILocation(line: 96, column: 1, scope: !19)
