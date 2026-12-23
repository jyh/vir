; ModuleID = 'xm_fwd.c'
source_filename = "xm_fwd.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @xm_fwd(ptr noundef %p) #0 !dbg !10 {
entry:
  %p.addr = alloca ptr, align 8
  %q = alloca ptr, align 8
  store ptr %p, ptr %p.addr, align 8
    #dbg_declare(ptr %p.addr, !22, !DIExpression(), !23)
  %0 = load ptr, ptr %p.addr, align 8, !dbg !24
  %add.ptr = getelementptr inbounds i8, ptr %0, i64 3, !dbg !24
  store ptr %add.ptr, ptr %p.addr, align 8, !dbg !24
    #dbg_declare(ptr %q, !25, !DIExpression(), !26)
  %1 = load ptr, ptr %p.addr, align 8, !dbg !27
  %add.ptr1 = getelementptr inbounds i8, ptr %1, i64 2, !dbg !28
  store ptr %add.ptr1, ptr %q, align 8, !dbg !26
  %2 = load ptr, ptr %q, align 8, !dbg !29
  %add.ptr2 = getelementptr inbounds i8, ptr %2, i64 1, !dbg !30
  store ptr %add.ptr2, ptr %p.addr, align 8, !dbg !31
  %3 = load ptr, ptr %q, align 8, !dbg !32
  %4 = load i8, ptr %3, align 1, !dbg !33
  %conv = zext i8 %4 to i32, !dbg !33
  %5 = load ptr, ptr %p.addr, align 8, !dbg !34
  %6 = load i8, ptr %5, align 1, !dbg !35
  %conv3 = zext i8 %6 to i32, !dbg !35
  %add = add nsw i32 %conv, %conv3, !dbg !36
  ret i32 %add, !dbg !37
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
!8 = !DIFile(filename: "xm_fwd.c", directory: ".", checksumkind: CSK_MD5, checksum: "1f5db0f67687594cce024574f57be75e")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "xm_fwd", scope: !8, file: !8, line: 2, type: !11, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !21)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !16}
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
!23 = !DILocation(line: 2, column: 31, scope: !10)
!24 = !DILocation(line: 2, column: 38, scope: !10)
!25 = !DILocalVariable(name: "q", scope: !10, file: !8, line: 2, type: !16)
!26 = !DILocation(line: 2, column: 59, scope: !10)
!27 = !DILocation(line: 2, column: 63, scope: !10)
!28 = !DILocation(line: 2, column: 65, scope: !10)
!29 = !DILocation(line: 2, column: 74, scope: !10)
!30 = !DILocation(line: 2, column: 76, scope: !10)
!31 = !DILocation(line: 2, column: 72, scope: !10)
!32 = !DILocation(line: 2, column: 89, scope: !10)
!33 = !DILocation(line: 2, column: 88, scope: !10)
!34 = !DILocation(line: 2, column: 94, scope: !10)
!35 = !DILocation(line: 2, column: 93, scope: !10)
!36 = !DILocation(line: 2, column: 91, scope: !10)
!37 = !DILocation(line: 2, column: 81, scope: !10)
