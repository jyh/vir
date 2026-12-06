; ModuleID = 'rh_free.c'
source_filename = "rh_free.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define ptr @rh_free(i64 noundef %n) #0 !dbg !10 {
entry:
  %n.addr = alloca i64, align 8
  %b = alloca ptr, align 8
  store i64 %n, ptr %n.addr, align 8
    #dbg_declare(ptr %n.addr, !17, !DIExpression(), !18)
    #dbg_declare(ptr %b, !19, !DIExpression(), !20)
  %call = call ptr @malloc(i64 noundef 4) #3, !dbg !21
  store ptr %call, ptr %b, align 8, !dbg !20
  %0 = load ptr, ptr %b, align 8, !dbg !22
  %arrayidx = getelementptr inbounds i8, ptr %0, i64 0, !dbg !22
  store i8 1, ptr %arrayidx, align 1, !dbg !23
  %1 = load i64, ptr %n.addr, align 8, !dbg !24
  %cmp = icmp sgt i64 %1, 0, !dbg !26
  br i1 %cmp, label %if.then, label %if.end, !dbg !26

if.then:                                          ; preds = %entry
  %2 = load ptr, ptr %b, align 8, !dbg !27
  call void @free(ptr noundef %2), !dbg !28
  br label %if.end, !dbg !28

if.end:                                           ; preds = %if.then, %entry
  %3 = load ptr, ptr %b, align 8, !dbg !29
  ret ptr %3, !dbg !30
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
!llvm.ident = !{!9}

!0 = !{i32 2, !"SDK Version", [2 x i32] [i32 27, i32 2]}
!1 = !{i32 7, !"Dwarf Version", i32 5}
!2 = !{i32 2, !"Debug Info Version", i32 3}
!3 = !{i32 1, !"wchar_size", i32 4}
!4 = !{i32 8, !"PIC Level", i32 2}
!5 = !{i32 7, !"uwtable", i32 1}
!6 = !{i32 7, !"frame-pointer", i32 1}
!7 = distinct !DICompileUnit(language: DW_LANG_C11, file: !8, producer: "Apple clang version 21.0.0 (clang-2100.4.1.1)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, splitDebugInlining: false, nameTableKind: Apple, sysroot: "/Applications/Xcode.app/Contents/Developer/Platforms/MacOSX.platform/Developer/SDKs/MacOSX.sdk", sdk: "MacOSX.sdk")
!8 = !DIFile(filename: "rh_free.c", directory: ".", checksumkind: CSK_MD5, checksum: "c72a2df25adb32907c978c0268556b48")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "rh_free", scope: !8, file: !8, line: 5, type: !11, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !16)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !15}
!13 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !14, size: 64)
!14 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!15 = !DIBasicType(name: "long", size: 64, encoding: DW_ATE_signed)
!16 = !{}
!17 = !DILocalVariable(name: "n", arg: 1, scope: !10, file: !8, line: 5, type: !15)
!18 = !DILocation(line: 5, column: 20, scope: !10)
!19 = !DILocalVariable(name: "b", scope: !10, file: !8, line: 7, type: !13)
!20 = !DILocation(line: 7, column: 8, scope: !10)
!21 = !DILocation(line: 7, column: 12, scope: !10)
!22 = !DILocation(line: 9, column: 2, scope: !10)
!23 = !DILocation(line: 9, column: 7, scope: !10)
!24 = !DILocation(line: 10, column: 6, scope: !25)
!25 = distinct !DILexicalBlock(scope: !10, file: !8, line: 10, column: 6)
!26 = !DILocation(line: 10, column: 8, scope: !25)
!27 = !DILocation(line: 11, column: 8, scope: !25)
!28 = !DILocation(line: 11, column: 3, scope: !25)
!29 = !DILocation(line: 12, column: 9, scope: !10)
!30 = !DILocation(line: 12, column: 2, scope: !10)
