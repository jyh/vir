; ModuleID = 'free_realloc.c'
source_filename = "free_realloc.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @free_realloc(i32 noundef %n) #0 !dbg !14 {
entry:
  %n.addr = alloca i32, align 4
  %p = alloca ptr, align 8
  %q = alloca ptr, align 8
  store i32 %n, ptr %n.addr, align 4
    #dbg_declare(ptr %n.addr, !21, !DIExpression(), !22)
    #dbg_declare(ptr %p, !23, !DIExpression(), !25)
  %call = call ptr @malloc(i64 noundef 4) #3, !dbg !26
  store ptr %call, ptr %p, align 8, !dbg !25
  %0 = load ptr, ptr %p, align 8, !dbg !27
  call void @free(ptr noundef %0), !dbg !28
    #dbg_declare(ptr %q, !29, !DIExpression(), !30)
  %call1 = call ptr @malloc(i64 noundef 4) #3, !dbg !31
  store ptr %call1, ptr %q, align 8, !dbg !30
  %1 = load i32, ptr %n.addr, align 4, !dbg !32
  %conv = trunc i32 %1 to i8, !dbg !33
  %2 = load ptr, ptr %q, align 8, !dbg !34
  %arrayidx = getelementptr inbounds i8, ptr %2, i64 0, !dbg !34
  store i8 %conv, ptr %arrayidx, align 1, !dbg !35
  %3 = load ptr, ptr %p, align 8, !dbg !36
  %arrayidx2 = getelementptr inbounds i8, ptr %3, i64 0, !dbg !36
  %4 = load i8, ptr %arrayidx2, align 1, !dbg !36
  %conv3 = zext i8 %4 to i32, !dbg !36
  ret i32 %conv3, !dbg !37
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
!8 = !DIFile(filename: "free_realloc.c", directory: ".", checksumkind: CSK_MD5, checksum: "8c66f840989cd3eff11e7b12ad5f2351")
!9 = !{!10}
!10 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint8_t", file: !11, line: 31, baseType: !12)
!11 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint8_t.h", directory: "", checksumkind: CSK_MD5, checksum: "8b64ccf8c67b8c006b07b8daf1b49be5")
!12 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!13 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!14 = distinct !DISubprogram(name: "free_realloc", scope: !8, file: !8, line: 3, type: !15, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !20)
!15 = !DISubroutineType(types: !16)
!16 = !{!17, !17}
!17 = !DIDerivedType(tag: DW_TAG_typedef, name: "int32_t", file: !18, line: 30, baseType: !19)
!18 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/sys/_types/_int32_t.h", directory: "", checksumkind: CSK_MD5, checksum: "d23e8406e80ee79983f28509c741fa17")
!19 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!20 = !{}
!21 = !DILocalVariable(name: "n", arg: 1, scope: !14, file: !8, line: 3, type: !17)
!22 = !DILocation(line: 3, column: 30, scope: !14)
!23 = !DILocalVariable(name: "p", scope: !14, file: !8, line: 3, type: !24)
!24 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !10, size: 64)
!25 = !DILocation(line: 3, column: 44, scope: !14)
!26 = !DILocation(line: 3, column: 48, scope: !14)
!27 = !DILocation(line: 3, column: 64, scope: !14)
!28 = !DILocation(line: 3, column: 59, scope: !14)
!29 = !DILocalVariable(name: "q", scope: !14, file: !8, line: 3, type: !24)
!30 = !DILocation(line: 3, column: 77, scope: !14)
!31 = !DILocation(line: 3, column: 81, scope: !14)
!32 = !DILocation(line: 3, column: 108, scope: !14)
!33 = !DILocation(line: 3, column: 99, scope: !14)
!34 = !DILocation(line: 3, column: 92, scope: !14)
!35 = !DILocation(line: 3, column: 97, scope: !14)
!36 = !DILocation(line: 3, column: 118, scope: !14)
!37 = !DILocation(line: 3, column: 111, scope: !14)
