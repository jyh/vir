; ModuleID = 'c5_diff.c'
source_filename = "c5_diff.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i64 @c5_diff(ptr noundef %p, i32 noundef %n) #0 !dbg !10 {
entry:
  %p.addr = alloca ptr, align 8
  %n.addr = alloca i32, align 4
  %q = alloca ptr, align 8
  store ptr %p, ptr %p.addr, align 8
    #dbg_declare(ptr %p.addr, !25, !DIExpression(), !26)
  store i32 %n, ptr %n.addr, align 4
    #dbg_declare(ptr %n.addr, !27, !DIExpression(), !28)
    #dbg_declare(ptr %q, !29, !DIExpression(), !30)
  %0 = load ptr, ptr %p.addr, align 8, !dbg !31
  store ptr %0, ptr %q, align 8, !dbg !30
  br label %while.cond, !dbg !32

while.cond:                                       ; preds = %while.body, %entry
  %1 = load i32, ptr %n.addr, align 4, !dbg !33
  %cmp = icmp sgt i32 %1, 0, !dbg !34
  br i1 %cmp, label %land.rhs, label %land.end, !dbg !35

land.rhs:                                         ; preds = %while.cond
  %2 = load ptr, ptr %p.addr, align 8, !dbg !36
  %3 = load i8, ptr %2, align 1, !dbg !37
  %conv = zext i8 %3 to i32, !dbg !37
  %tobool = icmp ne i32 %conv, 0, !dbg !35
  br label %land.end

land.end:                                         ; preds = %land.rhs, %while.cond
  %4 = phi i1 [ false, %while.cond ], [ %tobool, %land.rhs ], !dbg !38
  br i1 %4, label %while.body, label %while.end, !dbg !32

while.body:                                       ; preds = %land.end
  %5 = load ptr, ptr %p.addr, align 8, !dbg !39
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %5, i32 1, !dbg !39
  store ptr %incdec.ptr, ptr %p.addr, align 8, !dbg !39
  %6 = load i32, ptr %n.addr, align 4, !dbg !41
  %dec = add nsw i32 %6, -1, !dbg !41
  store i32 %dec, ptr %n.addr, align 4, !dbg !41
  br label %while.cond, !dbg !32, !llvm.loop !42

while.end:                                        ; preds = %land.end
  %7 = load ptr, ptr %p.addr, align 8, !dbg !45
  %8 = load ptr, ptr %q, align 8, !dbg !46
  %sub.ptr.lhs.cast = ptrtoint ptr %7 to i64, !dbg !47
  %sub.ptr.rhs.cast = ptrtoint ptr %8 to i64, !dbg !47
  %sub.ptr.sub = sub i64 %sub.ptr.lhs.cast, %sub.ptr.rhs.cast, !dbg !47
  ret i64 %sub.ptr.sub, !dbg !48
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
!8 = !DIFile(filename: "c5_diff.c", directory: ".", checksumkind: CSK_MD5, checksum: "e3d8cdf723d70af6edc521958a42637c")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "c5_diff", scope: !8, file: !8, line: 2, type: !11, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !24)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !16, !21}
!13 = !DIDerivedType(tag: DW_TAG_typedef, name: "int64_t", file: !14, line: 30, baseType: !15)
!14 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int64_t.h", directory: "", checksumkind: CSK_MD5, checksum: "e6d85c1a9e23dbf7518ce3b162aac800")
!15 = !DIBasicType(name: "long long", size: 64, encoding: DW_ATE_signed)
!16 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !17, size: 64)
!17 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !18)
!18 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint8_t", file: !19, line: 31, baseType: !20)
!19 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint8_t.h", directory: "", checksumkind: CSK_MD5, checksum: "8b64ccf8c67b8c006b07b8daf1b49be5")
!20 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!21 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !22, line: 30, baseType: !23)
!22 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!23 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!24 = !{}
!25 = !DILocalVariable(name: "p", arg: 1, scope: !10, file: !8, line: 2, type: !16)
!26 = !DILocation(line: 2, column: 32, scope: !10)
!27 = !DILocalVariable(name: "n", arg: 2, scope: !10, file: !8, line: 2, type: !21)
!28 = !DILocation(line: 2, column: 43, scope: !10)
!29 = !DILocalVariable(name: "q", scope: !10, file: !8, line: 2, type: !16)
!30 = !DILocation(line: 2, column: 63, scope: !10)
!31 = !DILocation(line: 2, column: 67, scope: !10)
!32 = !DILocation(line: 2, column: 70, scope: !10)
!33 = !DILocation(line: 2, column: 77, scope: !10)
!34 = !DILocation(line: 2, column: 79, scope: !10)
!35 = !DILocation(line: 2, column: 83, scope: !10)
!36 = !DILocation(line: 2, column: 87, scope: !10)
!37 = !DILocation(line: 2, column: 86, scope: !10)
!38 = !DILocation(line: 0, scope: !10)
!39 = !DILocation(line: 2, column: 93, scope: !40)
!40 = distinct !DILexicalBlock(scope: !10, file: !8, line: 2, column: 90)
!41 = !DILocation(line: 2, column: 98, scope: !40)
!42 = distinct !{!42, !32, !43, !44}
!43 = !DILocation(line: 2, column: 102, scope: !10)
!44 = !{!"llvm.loop.mustprogress"}
!45 = !DILocation(line: 2, column: 111, scope: !10)
!46 = !DILocation(line: 2, column: 115, scope: !10)
!47 = !DILocation(line: 2, column: 113, scope: !10)
!48 = !DILocation(line: 2, column: 104, scope: !10)
