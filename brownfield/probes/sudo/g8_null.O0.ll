; ModuleID = 'g8_null.c'
source_filename = "g8_null.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define ptr @g8_null(ptr noundef %p, i32 noundef %n) #0 !dbg !10 {
entry:
  %retval = alloca ptr, align 8
  %p.addr = alloca ptr, align 8
  %n.addr = alloca i32, align 4
  %q = alloca ptr, align 8
  store ptr %p, ptr %p.addr, align 8
    #dbg_declare(ptr %p.addr, !21, !DIExpression(), !22)
  store i32 %n, ptr %n.addr, align 4
    #dbg_declare(ptr %n.addr, !23, !DIExpression(), !24)
    #dbg_declare(ptr %q, !25, !DIExpression(), !26)
  %0 = load ptr, ptr %p.addr, align 8, !dbg !27
  store ptr %0, ptr %q, align 8, !dbg !26
  %1 = load i32, ptr %n.addr, align 4, !dbg !28
  %cmp = icmp sgt i32 %1, 5, !dbg !30
  br i1 %cmp, label %if.then, label %if.end, !dbg !30

if.then:                                          ; preds = %entry
  store ptr null, ptr %retval, align 8, !dbg !31
  br label %return, !dbg !31

if.end:                                           ; preds = %entry
  br label %while.cond, !dbg !32

while.cond:                                       ; preds = %while.body, %if.end
  %2 = load i32, ptr %n.addr, align 4, !dbg !33
  %cmp1 = icmp sgt i32 %2, 0, !dbg !34
  br i1 %cmp1, label %while.body, label %while.end, !dbg !32

while.body:                                       ; preds = %while.cond
  %3 = load ptr, ptr %q, align 8, !dbg !35
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %3, i32 1, !dbg !35
  store ptr %incdec.ptr, ptr %q, align 8, !dbg !35
  %4 = load i32, ptr %n.addr, align 4, !dbg !37
  %dec = add nsw i32 %4, -1, !dbg !37
  store i32 %dec, ptr %n.addr, align 4, !dbg !37
  br label %while.cond, !dbg !32, !llvm.loop !38

while.end:                                        ; preds = %while.cond
  %5 = load ptr, ptr %q, align 8, !dbg !41
  store ptr %5, ptr %retval, align 8, !dbg !42
  br label %return, !dbg !42

return:                                           ; preds = %while.end, %if.then
  %6 = load ptr, ptr %retval, align 8, !dbg !43
  ret ptr %6, !dbg !43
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
!8 = !DIFile(filename: "g8_null.c", directory: ".", checksumkind: CSK_MD5, checksum: "239eb9ea31cd8de8ba13a73f4c71b0be")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "g8_null", scope: !8, file: !8, line: 3, type: !11, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !20)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !13, !17}
!13 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !14, size: 64)
!14 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint8_t", file: !15, line: 31, baseType: !16)
!15 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint8_t.h", directory: "", checksumkind: CSK_MD5, checksum: "8b64ccf8c67b8c006b07b8daf1b49be5")
!16 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!17 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !18, line: 30, baseType: !19)
!18 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!19 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!20 = !{}
!21 = !DILocalVariable(name: "p", arg: 1, scope: !10, file: !8, line: 3, type: !13)
!22 = !DILocation(line: 3, column: 27, scope: !10)
!23 = !DILocalVariable(name: "n", arg: 2, scope: !10, file: !8, line: 3, type: !17)
!24 = !DILocation(line: 3, column: 38, scope: !10)
!25 = !DILocalVariable(name: "q", scope: !10, file: !8, line: 3, type: !13)
!26 = !DILocation(line: 3, column: 52, scope: !10)
!27 = !DILocation(line: 3, column: 56, scope: !10)
!28 = !DILocation(line: 3, column: 63, scope: !29)
!29 = distinct !DILexicalBlock(scope: !10, file: !8, line: 3, column: 63)
!30 = !DILocation(line: 3, column: 65, scope: !29)
!31 = !DILocation(line: 3, column: 70, scope: !29)
!32 = !DILocation(line: 3, column: 83, scope: !10)
!33 = !DILocation(line: 3, column: 90, scope: !10)
!34 = !DILocation(line: 3, column: 92, scope: !10)
!35 = !DILocation(line: 3, column: 100, scope: !36)
!36 = distinct !DILexicalBlock(scope: !10, file: !8, line: 3, column: 97)
!37 = !DILocation(line: 3, column: 105, scope: !36)
!38 = distinct !{!38, !32, !39, !40}
!39 = !DILocation(line: 3, column: 109, scope: !10)
!40 = !{!"llvm.loop.mustprogress"}
!41 = !DILocation(line: 3, column: 118, scope: !10)
!42 = !DILocation(line: 3, column: 111, scope: !10)
!43 = !DILocation(line: 3, column: 121, scope: !10)
