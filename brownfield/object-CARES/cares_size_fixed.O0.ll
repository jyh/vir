; ModuleID = 'cares_size_fixed.c'
source_filename = "cares_size_fixed.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i64 @cares_size_fixed(ptr noundef %name) #0 !dbg !10 {
entry:
  %name.addr = alloca ptr, align 8
  %n = alloca i64, align 8
  store ptr %name, ptr %name.addr, align 8
    #dbg_declare(ptr %name.addr, !20, !DIExpression(), !21)
    #dbg_declare(ptr %n, !22, !DIExpression(), !23)
  store i64 0, ptr %n, align 8, !dbg !23
  br label %while.cond, !dbg !24

while.cond:                                       ; preds = %while.body, %entry
  %0 = load ptr, ptr %name.addr, align 8, !dbg !25
  %1 = load i64, ptr %n, align 8, !dbg !26
  %arrayidx = getelementptr inbounds nuw i8, ptr %0, i64 %1, !dbg !25
  %2 = load i8, ptr %arrayidx, align 1, !dbg !25
  %tobool = icmp ne i8 %2, 0, !dbg !24
  br i1 %tobool, label %while.body, label %while.end, !dbg !24

while.body:                                       ; preds = %while.cond
  %3 = load i64, ptr %n, align 8, !dbg !27
  %inc = add i64 %3, 1, !dbg !27
  store i64 %inc, ptr %n, align 8, !dbg !27
  br label %while.cond, !dbg !24, !llvm.loop !28

while.end:                                        ; preds = %while.cond
  %4 = load i64, ptr %n, align 8, !dbg !30
  %add = add i64 %4, 2, !dbg !31
  ret i64 %add, !dbg !32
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
!8 = !DIFile(filename: "cares_size_fixed.c", directory: ".", checksumkind: CSK_MD5, checksum: "1e40113649524c88a5df1026d0418b6b")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "cares_size_fixed", scope: !8, file: !8, line: 22, type: !11, scopeLine: 23, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !19)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !16}
!13 = !DIDerivedType(tag: DW_TAG_typedef, name: "size_t", file: !14, line: 18, baseType: !15)
!14 = !DIFile(filename: "/Applications/Xcode.app/Contents/Developer/Toolchains/XcodeDefault.xctoolchain/usr/lib/clang/21/include/__stddef_size_t.h", directory: "", checksumkind: CSK_MD5, checksum: "2c44e821a2b1951cde2eb0fb2e656867")
!15 = !DIBasicType(name: "unsigned long", size: 64, encoding: DW_ATE_unsigned)
!16 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !17, size: 64)
!17 = !DIDerivedType(tag: DW_TAG_const_type, baseType: !18)
!18 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!19 = !{}
!20 = !DILocalVariable(name: "name", arg: 1, scope: !10, file: !8, line: 22, type: !16)
!21 = !DILocation(line: 22, column: 30, scope: !10)
!22 = !DILocalVariable(name: "n", scope: !10, file: !8, line: 24, type: !13)
!23 = !DILocation(line: 24, column: 10, scope: !10)
!24 = !DILocation(line: 26, column: 3, scope: !10)
!25 = !DILocation(line: 26, column: 10, scope: !10)
!26 = !DILocation(line: 26, column: 15, scope: !10)
!27 = !DILocation(line: 27, column: 6, scope: !10)
!28 = distinct !{!28, !24, !27, !29}
!29 = !{!"llvm.loop.mustprogress"}
!30 = !DILocation(line: 28, column: 10, scope: !10)
!31 = !DILocation(line: 28, column: 12, scope: !10)
!32 = !DILocation(line: 28, column: 3, scope: !10)
