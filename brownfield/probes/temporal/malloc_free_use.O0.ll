; ModuleID = 'malloc_free_use.c'
source_filename = "malloc_free_use.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @malloc_free_use(i32 noundef %n) #0 !dbg !14 {
entry:
  %n.addr = alloca i32, align 4
  %p = alloca ptr, align 8
  store i32 %n, ptr %n.addr, align 4
    #dbg_declare(ptr %n.addr, !21, !DIExpression(), !22)
    #dbg_declare(ptr %p, !23, !DIExpression(), !25)
  %call = call ptr @malloc(i64 noundef 16) #3, !dbg !26
  store ptr %call, ptr %p, align 8, !dbg !25
  %0 = load i32, ptr %n.addr, align 4, !dbg !27
  %conv = trunc i32 %0 to i8, !dbg !28
  %1 = load ptr, ptr %p, align 8, !dbg !29
  %arrayidx = getelementptr inbounds i8, ptr %1, i64 0, !dbg !29
  store i8 %conv, ptr %arrayidx, align 1, !dbg !30
  %2 = load ptr, ptr %p, align 8, !dbg !31
  call void @free(ptr noundef %2), !dbg !32
  %3 = load ptr, ptr %p, align 8, !dbg !33
  %arrayidx1 = getelementptr inbounds i8, ptr %3, i64 0, !dbg !33
  %4 = load i8, ptr %arrayidx1, align 1, !dbg !33
  %conv2 = zext i8 %4 to i32, !dbg !33
  ret i32 %conv2, !dbg !34
}

; Function Attrs: allocsize(0)
declare ptr @malloc(i64 noundef) #1

declare void @free(ptr noundef) #2

attributes #0 = { noinline nounwind ssp uwtable(sync) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #1 = { allocsize(0) "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #2 = { "frame-pointer"="non-leaf" "no-trapping-math"="true" "probe-stack"="__chkstk_darwin" "stack-protector-buffer-size"="8" "target-cpu"="apple-m1" "target-features"="+aes,+altnzcv,+bti,+ccdp,+ccidx,+ccpp,+complxnum,+crc,+dit,+dotprod,+flagm,+fp-armv8,+fp16fml,+fptoint,+fullfp16,+jsconv,+lse,+neon,+pauth,+perfmon,+predres,+ras,+rcpc,+rdm,+sb,+sha2,+sha3,+specrestrict,+ssbs,+v8.1a,+v8.2a,+v8.3a,+v8.4a,+v8.5a,+v8a" }
attributes #3 = { allocsize(0) }

!llvm.module.flags = !{!0, !1, !2, !3, !4, !5, !6}
!llvm.dbg.cu = !{!7}
!llvm.ident = !{!13}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, retainedTypes: !9, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "malloc_free_use.c", directory: ".", checksumkind: CSK_MD5, checksum: "1a1691ec5fc4b7c18a94d923f6d92dab")
!9 = !{!10}
!10 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint8_t", file: !11, line: 31, baseType: !12)
!11 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint8_t.h", directory: "", checksumkind: CSK_MD5, checksum: "8b64ccf8c67b8c006b07b8daf1b49be5")
!12 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!13 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!14 = distinct !DISubprogram(name: "malloc_free_use", scope: !8, file: !8, line: 3, type: !15, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !20)
!15 = !DISubroutineType(types: !16)
!16 = !{!17, !17}
!17 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !18, line: 30, baseType: !19)
!18 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!19 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!20 = !{}
!21 = !DILocalVariable(name: "n", arg: 1, scope: !14, file: !8, line: 3, type: !17)
!22 = !DILocation(line: 3, column: 33, scope: !14)
!23 = !DILocalVariable(name: "p", scope: !14, file: !8, line: 3, type: !24)
!24 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !10, size: 64)
!25 = !DILocation(line: 3, column: 47, scope: !14)
!26 = !DILocation(line: 3, column: 51, scope: !14)
!27 = !DILocation(line: 3, column: 79, scope: !14)
!28 = !DILocation(line: 3, column: 70, scope: !14)
!29 = !DILocation(line: 3, column: 63, scope: !14)
!30 = !DILocation(line: 3, column: 68, scope: !14)
!31 = !DILocation(line: 3, column: 87, scope: !14)
!32 = !DILocation(line: 3, column: 82, scope: !14)
!33 = !DILocation(line: 3, column: 98, scope: !14)
!34 = !DILocation(line: 3, column: 91, scope: !14)
