; ModuleID = 'pe.c'
source_filename = "pe.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @pe(ptr noundef %b, i32 noundef %n, i32 noundef %k) #0 !dbg !10 {
entry:
  %b.addr = alloca ptr, align 8
  %n.addr = alloca i32, align 4
  %k.addr = alloca i32, align 4
  %p = alloca ptr, align 8
  %e = alloca ptr, align 8
  %c = alloca i32, align 4
  store ptr %b, ptr %b.addr, align 8
    #dbg_declare(ptr %b.addr, !18, !DIExpression(), !19)
  store i32 %n, ptr %n.addr, align 4
    #dbg_declare(ptr %n.addr, !20, !DIExpression(), !21)
  store i32 %k, ptr %k.addr, align 4
    #dbg_declare(ptr %k.addr, !22, !DIExpression(), !23)
    #dbg_declare(ptr %p, !24, !DIExpression(), !25)
  %0 = load ptr, ptr %b.addr, align 8, !dbg !26
  %1 = load i32, ptr %k.addr, align 4, !dbg !27
  %idx.ext = sext i32 %1 to i64, !dbg !28
  %add.ptr = getelementptr inbounds i8, ptr %0, i64 %idx.ext, !dbg !28
  store ptr %add.ptr, ptr %p, align 8, !dbg !25
    #dbg_declare(ptr %e, !29, !DIExpression(), !30)
  %2 = load ptr, ptr %b.addr, align 8, !dbg !31
  %3 = load i32, ptr %n.addr, align 4, !dbg !32
  %idx.ext1 = sext i32 %3 to i64, !dbg !33
  %add.ptr2 = getelementptr inbounds i8, ptr %2, i64 %idx.ext1, !dbg !33
  store ptr %add.ptr2, ptr %e, align 8, !dbg !30
    #dbg_declare(ptr %c, !34, !DIExpression(), !35)
  store i32 0, ptr %c, align 4, !dbg !35
  br label %while.cond, !dbg !36

while.cond:                                       ; preds = %while.body, %entry
  %4 = load ptr, ptr %p, align 8, !dbg !37
  %5 = load ptr, ptr %e, align 8, !dbg !38
  %cmp = icmp ne ptr %4, %5, !dbg !39
  br i1 %cmp, label %while.body, label %while.end, !dbg !36

while.body:                                       ; preds = %while.cond
  %6 = load i32, ptr %c, align 4, !dbg !40
  %7 = load ptr, ptr %p, align 8, !dbg !42
  %8 = load i8, ptr %7, align 1, !dbg !43
  %conv = zext i8 %8 to i32, !dbg !43
  %add = add nsw i32 %6, %conv, !dbg !44
  store i32 %add, ptr %c, align 4, !dbg !45
  %9 = load ptr, ptr %p, align 8, !dbg !46
  %add.ptr3 = getelementptr inbounds i8, ptr %9, i64 1, !dbg !47
  store ptr %add.ptr3, ptr %p, align 8, !dbg !48
  br label %while.cond, !dbg !36, !llvm.loop !49

while.end:                                        ; preds = %while.cond
  %10 = load ptr, ptr %p, align 8, !dbg !52
  %11 = load ptr, ptr %b.addr, align 8, !dbg !54
  %12 = load i32, ptr %k.addr, align 4, !dbg !55
  %idx.ext4 = sext i32 %12 to i64, !dbg !56
  %add.ptr5 = getelementptr inbounds i8, ptr %11, i64 %idx.ext4, !dbg !56
  %cmp6 = icmp eq ptr %10, %add.ptr5, !dbg !57
  br i1 %cmp6, label %if.then, label %if.end, !dbg !57

if.then:                                          ; preds = %while.end
  %13 = load i32, ptr %c, align 4, !dbg !58
  %add8 = add nsw i32 %13, 1000, !dbg !59
  store i32 %add8, ptr %c, align 4, !dbg !60
  br label %if.end, !dbg !61

if.end:                                           ; preds = %if.then, %while.end
  %14 = load i32, ptr %c, align 4, !dbg !62
  ret i32 %14, !dbg !63
}

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!9}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "pe.c", directory: ".", checksumkind: CSK_MD5, checksum: "21a4bbf6498ab5241fddd33e76c6ed72")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "pe", scope: !8, file: !8, line: 3, type: !11, scopeLine: 4, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !17)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !14, !13, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !15, size: 64)
!15 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !16)
!16 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!17 = !{}
!18 = !DILocalVariable(name: "b", arg: 1, scope: !10, file: !8, line: 3, type: !14)
!19 = !DILocation(line: 3, column: 29, scope: !10)
!20 = !DILocalVariable(name: "n", arg: 2, scope: !10, file: !8, line: 3, type: !13)
!21 = !DILocation(line: 3, column: 36, scope: !10)
!22 = !DILocalVariable(name: "k", arg: 3, scope: !10, file: !8, line: 3, type: !13)
!23 = !DILocation(line: 3, column: 43, scope: !10)
!24 = !DILocalVariable(name: "p", scope: !10, file: !8, line: 5, type: !14)
!25 = !DILocation(line: 5, column: 23, scope: !10)
!26 = !DILocation(line: 5, column: 27, scope: !10)
!27 = !DILocation(line: 5, column: 31, scope: !10)
!28 = !DILocation(line: 5, column: 29, scope: !10)
!29 = !DILocalVariable(name: "e", scope: !10, file: !8, line: 5, type: !14)
!30 = !DILocation(line: 5, column: 35, scope: !10)
!31 = !DILocation(line: 5, column: 39, scope: !10)
!32 = !DILocation(line: 5, column: 43, scope: !10)
!33 = !DILocation(line: 5, column: 41, scope: !10)
!34 = !DILocalVariable(name: "c", scope: !10, file: !8, line: 6, type: !13)
!35 = !DILocation(line: 6, column: 6, scope: !10)
!36 = !DILocation(line: 7, column: 2, scope: !10)
!37 = !DILocation(line: 7, column: 9, scope: !10)
!38 = !DILocation(line: 7, column: 14, scope: !10)
!39 = !DILocation(line: 7, column: 11, scope: !10)
!40 = !DILocation(line: 8, column: 7, scope: !41)
!41 = distinct !DILexicalBlock(scope: !10, file: !8, line: 7, column: 17)
!42 = !DILocation(line: 8, column: 12, scope: !41)
!43 = !DILocation(line: 8, column: 11, scope: !41)
!44 = !DILocation(line: 8, column: 9, scope: !41)
!45 = !DILocation(line: 8, column: 5, scope: !41)
!46 = !DILocation(line: 9, column: 7, scope: !41)
!47 = !DILocation(line: 9, column: 9, scope: !41)
!48 = !DILocation(line: 9, column: 5, scope: !41)
!49 = distinct !{!49, !36, !50, !51}
!50 = !DILocation(line: 10, column: 2, scope: !10)
!51 = !{!"llvm.loop.mustprogress"}
!52 = !DILocation(line: 11, column: 6, scope: !53)
!53 = distinct !DILexicalBlock(scope: !10, file: !8, line: 11, column: 6)
!54 = !DILocation(line: 11, column: 11, scope: !53)
!55 = !DILocation(line: 11, column: 15, scope: !53)
!56 = !DILocation(line: 11, column: 13, scope: !53)
!57 = !DILocation(line: 11, column: 8, scope: !53)
!58 = !DILocation(line: 12, column: 7, scope: !53)
!59 = !DILocation(line: 12, column: 9, scope: !53)
!60 = !DILocation(line: 12, column: 5, scope: !53)
!61 = !DILocation(line: 12, column: 3, scope: !53)
!62 = !DILocation(line: 13, column: 9, scope: !10)
!63 = !DILocation(line: 13, column: 2, scope: !10)
