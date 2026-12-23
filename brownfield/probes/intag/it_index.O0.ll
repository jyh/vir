; ModuleID = 'it_index.c'
source_filename = "it_index.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define i32 @it_index(ptr noundef %av, i32 noundef %k) #0 !dbg !10 {
entry:
  %av.addr = alloca ptr, align 8
  %k.addr = alloca i32, align 4
  store ptr %av, ptr %av.addr, align 8
    #dbg_declare(ptr %av.addr, !18, !DIExpression(), !19)
  store i32 %k, ptr %k.addr, align 4
    #dbg_declare(ptr %k.addr, !20, !DIExpression(), !21)
  %0 = load ptr, ptr %av.addr, align 8, !dbg !22
  %arrayidx = getelementptr inbounds ptr, ptr %0, i64 0, !dbg !22
  %1 = load ptr, ptr %arrayidx, align 8, !dbg !22
  %2 = load i32, ptr %k.addr, align 4, !dbg !23
  %idxprom = sext i32 %2 to i64, !dbg !22
  %arrayidx1 = getelementptr inbounds i8, ptr %1, i64 %idxprom, !dbg !22
  %3 = load i8, ptr %arrayidx1, align 1, !dbg !22
  %conv = sext i8 %3 to i32, !dbg !22
  ret i32 %conv, !dbg !24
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
!8 = !DIFile(filename: "it_index.c", directory: ".", checksumkind: CSK_MD5, checksum: "8c61ddc0dc7749dec7418b0219bc0bb0")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "it_index", scope: !8, file: !8, line: 2, type: !11, scopeLine: 3, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !17)
!11 = !DISubroutineType(types: !12)
!12 = !{!13, !14, !13}
!13 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!14 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !15, size: 64)
!15 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !16, size: 64)
!16 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!17 = !{}
!18 = !DILocalVariable(name: "av", arg: 1, scope: !10, file: !8, line: 2, type: !14)
!19 = !DILocation(line: 2, column: 21, scope: !10)
!20 = !DILocalVariable(name: "k", arg: 2, scope: !10, file: !8, line: 2, type: !13)
!21 = !DILocation(line: 2, column: 29, scope: !10)
!22 = !DILocation(line: 4, column: 9, scope: !10)
!23 = !DILocation(line: 4, column: 15, scope: !10)
!24 = !DILocation(line: 4, column: 2, scope: !10)
