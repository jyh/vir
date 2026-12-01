; ModuleID = 'g6a_wide.c'
source_filename = "g6a_wide.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i64 @g6a_wide(ptr noundef %p, i32 noundef %n) #0 !dbg !15 {
entry:
  %retval = alloca i64, align 8
  %p.addr = alloca ptr, align 8
  %n.addr = alloca i32, align 4
  %q = alloca ptr, align 8
  store ptr %p, ptr %p.addr, align 8
    #dbg_declare(ptr %p.addr, !26, !DIExpression(), !27)
  store i32 %n, ptr %n.addr, align 4
    #dbg_declare(ptr %n.addr, !28, !DIExpression(), !29)
    #dbg_declare(ptr %q, !30, !DIExpression(), !31)
  %0 = load ptr, ptr %p.addr, align 8, !dbg !32
  store ptr %0, ptr %q, align 8, !dbg !31
  %1 = load ptr, ptr %q, align 8, !dbg !33
  %2 = load ptr, ptr %p.addr, align 8, !dbg !35
  %sub.ptr.lhs.cast = ptrtoint ptr %1 to i64, !dbg !36
  %sub.ptr.rhs.cast = ptrtoint ptr %2 to i64, !dbg !36
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !36
  %3 = load i32, ptr %n.addr, align 4, !dbg !37
  %conv = sext i32 %3 to i64, !dbg !37
  %cmp = icmp sgt i64 %sub.ptr.sub, %conv, !dbg !38
  br i1 %cmp, label %if.then, label %if.end, !dbg !38

if.then:                                          ; preds = %entry
  store i64 -1, ptr %retval, align 8, !dbg !39
  br label %return, !dbg !39

if.end:                                           ; preds = %entry
  %4 = load ptr, ptr %q, align 8, !dbg !40
  store i32 5, ptr %4, align 4, !dbg !41
  store i64 0, ptr %retval, align 8, !dbg !42
  br label %return, !dbg !42

return:                                           ; preds = %if.end, %if.then
  %5 = load i64, ptr %retval, align 8, !dbg !43
  ret i64 %5, !dbg !43
}

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!14}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !9, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "g6a_wide.c", directory: ".", checksumkind: CSK_MD5, checksum: "7385b6dd372298fe5f397ebe1e9047fc")
!9 = !{!10}
!10 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !11, size: 64)
!11 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !12, line: 30, baseType: !13)
!12 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!15 = distinct !DISubprogram(name: "g6a_wide", scope: !8, file: !8, line: 2, type: !16, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !25)
!16 = !DISubroutineType(types: !17)
!17 = !{!18, !21, !11}
!18 = !DIDerivedType(tag: DW_TAG_typedef, name: "int64_t", file: !19, line: 30, baseType: !20)
!19 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int64_t.h", directory: "", checksumkind: CSK_MD5, checksum: "e6d85c1a9e23dbf7518ce3b162aac800")
!20 = !DIBasicType(name: "long long", size: 64, encoding: DW_ATE_signed)
!21 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !22, size: 64)
!22 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint8_t", file: !23, line: 31, baseType: !24)
!23 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint8_t.h", directory: "", checksumkind: CSK_MD5, checksum: "8b64ccf8c67b8c006b07b8daf1b49be5")
!24 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!25 = !{}
!26 = !DILocalVariable(name: "p", arg: 1, scope: !15, file: !8, line: 2, type: !21)
!27 = !DILocation(line: 2, column: 27, scope: !15)
!28 = !DILocalVariable(name: "n", arg: 2, scope: !15, file: !8, line: 2, type: !11)
!29 = !DILocation(line: 2, column: 38, scope: !15)
!30 = !DILocalVariable(name: "q", scope: !15, file: !8, line: 2, type: !21)
!31 = !DILocation(line: 2, column: 52, scope: !15)
!32 = !DILocation(line: 2, column: 56, scope: !15)
!33 = !DILocation(line: 2, column: 63, scope: !34)
!34 = distinct !DILexicalBlock(scope: !15, file: !8, line: 2, column: 63)
!35 = !DILocation(line: 2, column: 67, scope: !34)
!36 = !DILocation(line: 2, column: 65, scope: !34)
!37 = !DILocation(line: 2, column: 71, scope: !34)
!38 = !DILocation(line: 2, column: 69, scope: !34)
!39 = !DILocation(line: 2, column: 74, scope: !34)
!40 = !DILocation(line: 2, column: 97, scope: !15)
!41 = !DILocation(line: 2, column: 99, scope: !15)
!42 = !DILocation(line: 2, column: 104, scope: !15)
!43 = !DILocation(line: 2, column: 114, scope: !15)
