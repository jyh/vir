; ModuleID = 'vn.c'
source_filename = "vn.c"
target datalayout = "e-m:o-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-n32:64-S128-Fn32"
target triple = "arm64-apple-macosx27.2.0"

; Function Attrs: noinline nounwind ssp uwtable(sync)
define void @vn(ptr noundef %s) #0 !dbg !10 {
entry:
  %s.addr = alloca ptr, align 8
  %w = alloca ptr, align 8
  store ptr %s, ptr %s.addr, align 8
    #dbg_declare(ptr %s.addr, !16, !DIExpression(), !17)
    #dbg_declare(ptr %w, !18, !DIExpression(), !19)
  %0 = load ptr, ptr %s.addr, align 8, !dbg !20
  store ptr %0, ptr %w, align 8, !dbg !19
  %1 = load ptr, ptr %s.addr, align 8, !dbg !21
  %2 = load i8, ptr %1, align 1, !dbg !23
  %tobool = icmp ne i8 %2, 0, !dbg !23
  br i1 %tobool, label %if.end, label %if.then, !dbg !24

if.then:                                          ; preds = %entry
  br label %return, !dbg !25

if.end:                                           ; preds = %entry
  br label %while.cond, !dbg !26

while.cond:                                       ; preds = %if.end19, %if.end
  %3 = load ptr, ptr %s.addr, align 8, !dbg !27
  %4 = load i8, ptr %3, align 1, !dbg !28
  %tobool1 = icmp ne i8 %4, 0, !dbg !26
  br i1 %tobool1, label %while.body, label %while.end22.loopexit, !dbg !26

while.body:                                       ; preds = %while.cond
  %5 = load ptr, ptr %s.addr, align 8, !dbg !29
  %6 = load i8, ptr %5, align 1, !dbg !32
  %conv = sext i8 %6 to i32, !dbg !32
  %cmp = icmp eq i32 %conv, 99, !dbg !33
  br i1 %cmp, label %if.then3, label %if.end19, !dbg !33

if.then3:                                         ; preds = %while.body
  br label %while.cond4, !dbg !34

while.cond4:                                      ; preds = %while.body15, %if.then3
  %7 = load ptr, ptr %s.addr, align 8, !dbg !36
  %8 = load i8, ptr %7, align 1, !dbg !37
  %conv5 = sext i8 %8 to i32, !dbg !37
  %tobool6 = icmp ne i32 %conv5, 0, !dbg !37
  br i1 %tobool6, label %land.rhs, label %land.end14, !dbg !38

land.rhs:                                         ; preds = %while.cond4
  %9 = load ptr, ptr %s.addr, align 8, !dbg !39
  %10 = load i8, ptr %9, align 1, !dbg !40
  %conv7 = sext i8 %10 to i32, !dbg !40
  %cmp8 = icmp eq i32 %conv7, 97, !dbg !41
  br i1 %cmp8, label %land.rhs10, label %land.end, !dbg !42

land.rhs10:                                       ; preds = %land.rhs
  %11 = load ptr, ptr %s.addr, align 8, !dbg !43
  %arrayidx = getelementptr inbounds i8, ptr %11, i64 1, !dbg !43
  %12 = load i8, ptr %arrayidx, align 1, !dbg !43
  %conv11 = sext i8 %12 to i32, !dbg !43
  %cmp12 = icmp eq i32 %conv11, 98, !dbg !44
  br label %land.end

land.end:                                         ; preds = %land.rhs10, %land.rhs
  %13 = phi i1 [ false, %land.rhs ], [ %cmp12, %land.rhs10 ], !dbg !45
  %lnot = xor i1 %13, true, !dbg !46
  br label %land.end14

land.end14:                                       ; preds = %land.end, %while.cond4
  %14 = phi i1 [ false, %while.cond4 ], [ %lnot, %land.end ], !dbg !45
  br i1 %14, label %while.body15, label %while.end, !dbg !34

while.body15:                                     ; preds = %land.end14
  %15 = load ptr, ptr %s.addr, align 8, !dbg !47
  %incdec.ptr = getelementptr inbounds nuw i8, ptr %15, i32 1, !dbg !47
  store ptr %incdec.ptr, ptr %s.addr, align 8, !dbg !47
  br label %while.cond4, !dbg !34, !llvm.loop !48

while.end:                                        ; preds = %land.end14
  %16 = load ptr, ptr %s.addr, align 8, !dbg !50
  %17 = load i8, ptr %16, align 1, !dbg !52
  %tobool16 = icmp ne i8 %17, 0, !dbg !52
  br i1 %tobool16, label %if.end18, label %if.then17, !dbg !53

if.then17:                                        ; preds = %while.end
  br label %while.end22, !dbg !54

if.end18:                                         ; preds = %while.end
  br label %if.end19, !dbg !55

if.end19:                                         ; preds = %if.end18, %while.body
  %18 = load ptr, ptr %s.addr, align 8, !dbg !56
  %incdec.ptr20 = getelementptr inbounds nuw i8, ptr %18, i32 1, !dbg !56
  store ptr %incdec.ptr20, ptr %s.addr, align 8, !dbg !56
  %19 = load i8, ptr %18, align 1, !dbg !57
  %20 = load ptr, ptr %w, align 8, !dbg !58
  %incdec.ptr21 = getelementptr inbounds nuw i8, ptr %20, i32 1, !dbg !58
  store ptr %incdec.ptr21, ptr %w, align 8, !dbg !58
  store i8 %19, ptr %20, align 1, !dbg !59
  br label %while.cond, !dbg !26, !llvm.loop !60

while.end22.loopexit:                             ; preds = %while.cond
  br label %while.end22, !dbg !62

while.end22:                                      ; preds = %while.end22.loopexit, %if.then17
  %21 = load ptr, ptr %w, align 8, !dbg !62
  store i8 0, ptr %21, align 1, !dbg !63
  br label %return, !dbg !64

return:                                           ; preds = %while.end22, %if.then
  ret void, !dbg !64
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
!8 = !DIFile(filename: "vn.c", directory: ".", checksumkind: CSK_MD5, checksum: "ee9ee48784059cd7378b4634ad23f808")
!9 = !{!"Apple clang version 21.0.0 (clang-2100.4.1.1)"}
!10 = distinct !DISubprogram(name: "vn", scope: !8, file: !8, line: 6, type: !11, scopeLine: 7, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !7, retainedNodes: !15)
!11 = !DISubroutineType(types: !12)
!12 = !{null, !13}
!13 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !14, size: 64)
!14 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!15 = !{}
!16 = !DILocalVariable(name: "s", arg: 1, scope: !10, file: !8, line: 6, type: !13)
!17 = !DILocation(line: 6, column: 15, scope: !10)
!18 = !DILocalVariable(name: "w", scope: !10, file: !8, line: 8, type: !13)
!19 = !DILocation(line: 8, column: 8, scope: !10)
!20 = !DILocation(line: 8, column: 12, scope: !10)
!21 = !DILocation(line: 10, column: 8, scope: !22)
!22 = distinct !DILexicalBlock(scope: !10, file: !8, line: 10, column: 6)
!23 = !DILocation(line: 10, column: 7, scope: !22)
!24 = !DILocation(line: 10, column: 6, scope: !22)
!25 = !DILocation(line: 11, column: 3, scope: !22)
!26 = !DILocation(line: 12, column: 2, scope: !10)
!27 = !DILocation(line: 12, column: 10, scope: !10)
!28 = !DILocation(line: 12, column: 9, scope: !10)
!29 = !DILocation(line: 13, column: 8, scope: !30)
!30 = distinct !DILexicalBlock(scope: !31, file: !8, line: 13, column: 7)
!31 = distinct !DILexicalBlock(scope: !10, file: !8, line: 12, column: 13)
!32 = !DILocation(line: 13, column: 7, scope: !30)
!33 = !DILocation(line: 13, column: 10, scope: !30)
!34 = !DILocation(line: 14, column: 4, scope: !35)
!35 = distinct !DILexicalBlock(scope: !30, file: !8, line: 13, column: 18)
!36 = !DILocation(line: 14, column: 12, scope: !35)
!37 = !DILocation(line: 14, column: 11, scope: !35)
!38 = !DILocation(line: 14, column: 14, scope: !35)
!39 = !DILocation(line: 14, column: 21, scope: !35)
!40 = !DILocation(line: 14, column: 20, scope: !35)
!41 = !DILocation(line: 14, column: 23, scope: !35)
!42 = !DILocation(line: 14, column: 31, scope: !35)
!43 = !DILocation(line: 14, column: 35, scope: !35)
!44 = !DILocation(line: 14, column: 40, scope: !35)
!45 = !DILocation(line: 0, scope: !35)
!46 = !DILocation(line: 14, column: 17, scope: !35)
!47 = !DILocation(line: 15, column: 6, scope: !35)
!48 = distinct !{!48, !34, !47, !49}
!49 = !{!"llvm.loop.mustprogress"}
!50 = !DILocation(line: 16, column: 10, scope: !51)
!51 = distinct !DILexicalBlock(scope: !35, file: !8, line: 16, column: 8)
!52 = !DILocation(line: 16, column: 9, scope: !51)
!53 = !DILocation(line: 16, column: 8, scope: !51)
!54 = !DILocation(line: 17, column: 5, scope: !51)
!55 = !DILocation(line: 18, column: 3, scope: !35)
!56 = !DILocation(line: 19, column: 12, scope: !31)
!57 = !DILocation(line: 19, column: 10, scope: !31)
!58 = !DILocation(line: 19, column: 5, scope: !31)
!59 = !DILocation(line: 19, column: 8, scope: !31)
!60 = distinct !{!60, !26, !61, !49}
!61 = !DILocation(line: 20, column: 2, scope: !10)
!62 = !DILocation(line: 21, column: 3, scope: !10)
!63 = !DILocation(line: 21, column: 5, scope: !10)
!64 = !DILocation(line: 22, column: 1, scope: !10)
