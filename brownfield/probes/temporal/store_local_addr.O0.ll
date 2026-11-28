; ModuleID = 'store_local_addr.c'
source_filename = "store_local_addr.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define void @store_local_addr(ptr noundef %out) #0 !dbg !10 {
entry:
  %out.addr = alloca ptr, align 8
  %b = alloca [4 x i8], align 1
  store ptr %out, ptr %out.addr, align 8
    #dbg_declare(ptr %out.addr, !19, !DIExpression(), !20)
    #dbg_declare(ptr %b, !21, !DIExpression(), !25)
  %arrayidx = getelementptr inbounds [4 x i8], ptr %b, i64 0, i64 0, !dbg !26
  store i8 1, ptr %arrayidx, align 1, !dbg !27
  %arraydecay = getelementptr inbounds [4 x i8], ptr %b, i64 0, i64 0, !dbg !28
  %0 = load ptr, ptr %out.addr, align 8, !dbg !29
  store ptr %arraydecay, ptr %0, align 8, !dbg !30
  ret void, !dbg !31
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
!8 = !DIFile(filename: "store_local_addr.c", directory: ".", checksumkind: CSK_MD5, checksum: "a5fda0bb5a984ebe7d10a92a3bb810bd")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "store_local_addr", scope: !8, file: !8, line: 2, type: !11, scopeLine: 2, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !18)
!11 = !DISubroutineType(types: !12)
!12 = !{null, !13}
!13 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !14, size: 64)
!14 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !15, size: 64)
!15 = !DIDerivedType(tag: DW_TAG_typedef, name: "uint8_t", file: !16, line: 31, baseType: !17)
!16 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk/usr/include/_types/_uint8_t.h", directory: "", checksumkind: CSK_MD5, checksum: "8b64ccf8c67b8c006b07b8daf1b49be5")
!17 = !DIBasicType(name: "unsigned char", size: 8, encoding: DW_ATE_unsigned_char)
!18 = !{}
!19 = !DILocalVariable(name: "out", arg: 1, scope: !10, file: !8, line: 2, type: !13)
!20 = !DILocation(line: 2, column: 33, scope: !10)
!21 = !DILocalVariable(name: "b", scope: !10, file: !8, line: 2, type: !22)
!22 = !DICompositeType(tag: DW_TAG_array_type, baseType: !15, size: 32, elements: !23)
!23 = !{!24}
!24 = !DISubrange(count: 4)
!25 = !DILocation(line: 2, column: 48, scope: !10)
!26 = !DILocation(line: 2, column: 54, scope: !10)
!27 = !DILocation(line: 2, column: 59, scope: !10)
!28 = !DILocation(line: 2, column: 71, scope: !10)
!29 = !DILocation(line: 2, column: 65, scope: !10)
!30 = !DILocation(line: 2, column: 69, scope: !10)
!31 = !DILocation(line: 2, column: 74, scope: !10)
