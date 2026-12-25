; ModuleID = 'c1_move.c'
source_filename = "c1_move.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @c1_move(ptr noundef %p, i32 noundef %n) #0 !dbg !10 {
entry:
  %p.addr = alloca ptr, align 8
  %n.addr = alloca i32, align 4
  %s = alloca i32, align 4
  store ptr %p, ptr %p.addr, align 8
    #dbg_declare(ptr %p.addr, !22, !DIExpression(), !23)
  store i32 %n, ptr %n.addr, align 4
    #dbg_declare(ptr %n.addr, !24, !DIExpression(), !25)
    #dbg_declare(ptr %s, !26, !DIExpression(), !27)
  store i32 0, ptr %s, align 4, !dbg !27
  br label %while.cond, !dbg !28

while.cond:                                       ; preds = %while.body, %entry
  %0 = load i32, ptr %n.addr, align 4, !dbg !29
  %cmp = icmp sgt i32 %0, 0, !dbg !30
  br i1 %cmp, label %while.body, label %while.end, !dbg !28

while.body:                                       ; preds = %while.cond
  %1 = load ptr, ptr %p.addr, align 8, !dbg !31
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %1, i32 1, !dbg !31
  store ptr %incdec.ptr, ptr %p.addr, align 8, !dbg !31
  %2 = load i8, ptr %1, align 1, !dbg !33
  %conv = zext i8 %2 to i32, !dbg !33
  %3 = load i32, ptr %s, align 4, !dbg !34
  %add = add nsw i32 %3, %conv, !dbg !34
  store i32 %add, ptr %s, align 4, !dbg !34
  %4 = load i32, ptr %n.addr, align 4, !dbg !35
  %dec = add nsw i32 %4, -1, !dbg !35
  store i32 %dec, ptr %n.addr, align 4, !dbg !35
  br label %while.cond, !dbg !28, !llvm.loop !36

while.end:                                        ; preds = %while.cond
  %5 = load i32, ptr %s, align 4, !dbg !39
  ret i32 %5, !dbg !40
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
!8 = !DIFile(filename: "c1_move.c", directory: ".", checksumkind: CSK_MD5, checksum: "8da92b6ebeb3f4b9fda6a415ae7c05cd")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "c1_move", scope: !8, file: !8, line: 2, type: !11, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !21)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !16, !13}
!13 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !14, line: 30, baseType: !15)
!14 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!15 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!16 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !17, size: 64)
!17 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !18)
!18 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint8_t", file: !19, line: 31, baseType: !20)
!19 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint8_t.h", directory: "", checksumkind: CSK_MD5, checksum: "8b64ccf8c67b8c006b07b8daf1b49be5")
!20 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!21 = !{}
!22 = !DILocalVariable(name: "p", arg: 1, scope: !10, file: !8, line: 2, type: !16)
!23 = !DILocation(line: 2, column: 32, scope: !10)
!24 = !DILocalVariable(name: "n", arg: 2, scope: !10, file: !8, line: 2, type: !13)
!25 = !DILocation(line: 2, column: 43, scope: !10)
!26 = !DILocalVariable(name: "s", scope: !10, file: !8, line: 2, type: !13)
!27 = !DILocation(line: 2, column: 56, scope: !10)
!28 = !DILocation(line: 2, column: 63, scope: !10)
!29 = !DILocation(line: 2, column: 70, scope: !10)
!30 = !DILocation(line: 2, column: 72, scope: !10)
!31 = !DILocation(line: 2, column: 86, scope: !32)
!32 = distinct !DILexicalBlock(scope: !10, file: !8, line: 2, column: 77)
!33 = !DILocation(line: 2, column: 84, scope: !32)
!34 = !DILocation(line: 2, column: 81, scope: !32)
!35 = !DILocation(line: 2, column: 91, scope: !32)
!36 = distinct !{!36, !28, !37, !38}
!37 = !DILocation(line: 2, column: 95, scope: !10)
!38 = !{!"llvm.loop.mustprogress"}
!39 = !DILocation(line: 2, column: 104, scope: !10)
!40 = !DILocation(line: 2, column: 97, scope: !10)
