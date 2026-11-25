/-
  Kani harness 95: the kernel check `h95Check` (`FinalFMd.lean`) for the deposits of chunks
  49–97 (100 deposits each, from 1 001).
-/
import ColadaEngine.Percolator.Kani.FinalFMd

namespace ColadaEngine.Percolator.KaniFM
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani
set_option Elab.async false

theorem h95c49 : allFrom (fun x => h95Check x.toNat) 5901 100 = true := by decide +kernel
theorem h95c50 : allFrom (fun x => h95Check x.toNat) 6001 100 = true := by decide +kernel
theorem h95c51 : allFrom (fun x => h95Check x.toNat) 6101 100 = true := by decide +kernel
theorem h95c52 : allFrom (fun x => h95Check x.toNat) 6201 100 = true := by decide +kernel
theorem h95c53 : allFrom (fun x => h95Check x.toNat) 6301 100 = true := by decide +kernel
theorem h95c54 : allFrom (fun x => h95Check x.toNat) 6401 100 = true := by decide +kernel
theorem h95c55 : allFrom (fun x => h95Check x.toNat) 6501 100 = true := by decide +kernel
theorem h95c56 : allFrom (fun x => h95Check x.toNat) 6601 100 = true := by decide +kernel
theorem h95c57 : allFrom (fun x => h95Check x.toNat) 6701 100 = true := by decide +kernel
theorem h95c58 : allFrom (fun x => h95Check x.toNat) 6801 100 = true := by decide +kernel
theorem h95c59 : allFrom (fun x => h95Check x.toNat) 6901 100 = true := by decide +kernel
theorem h95c60 : allFrom (fun x => h95Check x.toNat) 7001 100 = true := by decide +kernel
theorem h95c61 : allFrom (fun x => h95Check x.toNat) 7101 100 = true := by decide +kernel
theorem h95c62 : allFrom (fun x => h95Check x.toNat) 7201 100 = true := by decide +kernel
theorem h95c63 : allFrom (fun x => h95Check x.toNat) 7301 100 = true := by decide +kernel
theorem h95c64 : allFrom (fun x => h95Check x.toNat) 7401 100 = true := by decide +kernel
theorem h95c65 : allFrom (fun x => h95Check x.toNat) 7501 100 = true := by decide +kernel
theorem h95c66 : allFrom (fun x => h95Check x.toNat) 7601 100 = true := by decide +kernel
theorem h95c67 : allFrom (fun x => h95Check x.toNat) 7701 100 = true := by decide +kernel
theorem h95c68 : allFrom (fun x => h95Check x.toNat) 7801 100 = true := by decide +kernel
theorem h95c69 : allFrom (fun x => h95Check x.toNat) 7901 100 = true := by decide +kernel
theorem h95c70 : allFrom (fun x => h95Check x.toNat) 8001 100 = true := by decide +kernel
theorem h95c71 : allFrom (fun x => h95Check x.toNat) 8101 100 = true := by decide +kernel
theorem h95c72 : allFrom (fun x => h95Check x.toNat) 8201 100 = true := by decide +kernel
theorem h95c73 : allFrom (fun x => h95Check x.toNat) 8301 100 = true := by decide +kernel
theorem h95c74 : allFrom (fun x => h95Check x.toNat) 8401 100 = true := by decide +kernel
theorem h95c75 : allFrom (fun x => h95Check x.toNat) 8501 100 = true := by decide +kernel
theorem h95c76 : allFrom (fun x => h95Check x.toNat) 8601 100 = true := by decide +kernel
theorem h95c77 : allFrom (fun x => h95Check x.toNat) 8701 100 = true := by decide +kernel
theorem h95c78 : allFrom (fun x => h95Check x.toNat) 8801 100 = true := by decide +kernel
theorem h95c79 : allFrom (fun x => h95Check x.toNat) 8901 100 = true := by decide +kernel
theorem h95c80 : allFrom (fun x => h95Check x.toNat) 9001 100 = true := by decide +kernel
theorem h95c81 : allFrom (fun x => h95Check x.toNat) 9101 100 = true := by decide +kernel
theorem h95c82 : allFrom (fun x => h95Check x.toNat) 9201 100 = true := by decide +kernel
theorem h95c83 : allFrom (fun x => h95Check x.toNat) 9301 100 = true := by decide +kernel
theorem h95c84 : allFrom (fun x => h95Check x.toNat) 9401 100 = true := by decide +kernel
theorem h95c85 : allFrom (fun x => h95Check x.toNat) 9501 100 = true := by decide +kernel
theorem h95c86 : allFrom (fun x => h95Check x.toNat) 9601 100 = true := by decide +kernel
theorem h95c87 : allFrom (fun x => h95Check x.toNat) 9701 100 = true := by decide +kernel
theorem h95c88 : allFrom (fun x => h95Check x.toNat) 9801 100 = true := by decide +kernel
theorem h95c89 : allFrom (fun x => h95Check x.toNat) 9901 100 = true := by decide +kernel
theorem h95c90 : allFrom (fun x => h95Check x.toNat) 10001 100 = true := by decide +kernel
theorem h95c91 : allFrom (fun x => h95Check x.toNat) 10101 100 = true := by decide +kernel
theorem h95c92 : allFrom (fun x => h95Check x.toNat) 10201 100 = true := by decide +kernel
theorem h95c93 : allFrom (fun x => h95Check x.toNat) 10301 100 = true := by decide +kernel
theorem h95c94 : allFrom (fun x => h95Check x.toNat) 10401 100 = true := by decide +kernel
theorem h95c95 : allFrom (fun x => h95Check x.toNat) 10501 100 = true := by decide +kernel
theorem h95c96 : allFrom (fun x => h95Check x.toNat) 10601 100 = true := by decide +kernel
theorem h95c97 : allFrom (fun x => h95Check x.toNat) 10701 100 = true := by decide +kernel

/-- Deposits 5901 to 10800. -/
theorem h95f2 : allFrom (fun x => h95Check x.toNat) 5901 4900 = true :=
  (allFrom_append (m := 100) (n := 4800) (k := 4900) (lo := 5901) (lo2 := 6001) h95c49
    (allFrom_append (m := 100) (n := 4700) (k := 4800) (lo := 6001) (lo2 := 6101) h95c50
    (allFrom_append (m := 100) (n := 4600) (k := 4700) (lo := 6101) (lo2 := 6201) h95c51
    (allFrom_append (m := 100) (n := 4500) (k := 4600) (lo := 6201) (lo2 := 6301) h95c52
    (allFrom_append (m := 100) (n := 4400) (k := 4500) (lo := 6301) (lo2 := 6401) h95c53
    (allFrom_append (m := 100) (n := 4300) (k := 4400) (lo := 6401) (lo2 := 6501) h95c54
    (allFrom_append (m := 100) (n := 4200) (k := 4300) (lo := 6501) (lo2 := 6601) h95c55
    (allFrom_append (m := 100) (n := 4100) (k := 4200) (lo := 6601) (lo2 := 6701) h95c56
    (allFrom_append (m := 100) (n := 4000) (k := 4100) (lo := 6701) (lo2 := 6801) h95c57
    (allFrom_append (m := 100) (n := 3900) (k := 4000) (lo := 6801) (lo2 := 6901) h95c58
    (allFrom_append (m := 100) (n := 3800) (k := 3900) (lo := 6901) (lo2 := 7001) h95c59
    (allFrom_append (m := 100) (n := 3700) (k := 3800) (lo := 7001) (lo2 := 7101) h95c60
    (allFrom_append (m := 100) (n := 3600) (k := 3700) (lo := 7101) (lo2 := 7201) h95c61
    (allFrom_append (m := 100) (n := 3500) (k := 3600) (lo := 7201) (lo2 := 7301) h95c62
    (allFrom_append (m := 100) (n := 3400) (k := 3500) (lo := 7301) (lo2 := 7401) h95c63
    (allFrom_append (m := 100) (n := 3300) (k := 3400) (lo := 7401) (lo2 := 7501) h95c64
    (allFrom_append (m := 100) (n := 3200) (k := 3300) (lo := 7501) (lo2 := 7601) h95c65
    (allFrom_append (m := 100) (n := 3100) (k := 3200) (lo := 7601) (lo2 := 7701) h95c66
    (allFrom_append (m := 100) (n := 3000) (k := 3100) (lo := 7701) (lo2 := 7801) h95c67
    (allFrom_append (m := 100) (n := 2900) (k := 3000) (lo := 7801) (lo2 := 7901) h95c68
    (allFrom_append (m := 100) (n := 2800) (k := 2900) (lo := 7901) (lo2 := 8001) h95c69
    (allFrom_append (m := 100) (n := 2700) (k := 2800) (lo := 8001) (lo2 := 8101) h95c70
    (allFrom_append (m := 100) (n := 2600) (k := 2700) (lo := 8101) (lo2 := 8201) h95c71
    (allFrom_append (m := 100) (n := 2500) (k := 2600) (lo := 8201) (lo2 := 8301) h95c72
    (allFrom_append (m := 100) (n := 2400) (k := 2500) (lo := 8301) (lo2 := 8401) h95c73
    (allFrom_append (m := 100) (n := 2300) (k := 2400) (lo := 8401) (lo2 := 8501) h95c74
    (allFrom_append (m := 100) (n := 2200) (k := 2300) (lo := 8501) (lo2 := 8601) h95c75
    (allFrom_append (m := 100) (n := 2100) (k := 2200) (lo := 8601) (lo2 := 8701) h95c76
    (allFrom_append (m := 100) (n := 2000) (k := 2100) (lo := 8701) (lo2 := 8801) h95c77
    (allFrom_append (m := 100) (n := 1900) (k := 2000) (lo := 8801) (lo2 := 8901) h95c78
    (allFrom_append (m := 100) (n := 1800) (k := 1900) (lo := 8901) (lo2 := 9001) h95c79
    (allFrom_append (m := 100) (n := 1700) (k := 1800) (lo := 9001) (lo2 := 9101) h95c80
    (allFrom_append (m := 100) (n := 1600) (k := 1700) (lo := 9101) (lo2 := 9201) h95c81
    (allFrom_append (m := 100) (n := 1500) (k := 1600) (lo := 9201) (lo2 := 9301) h95c82
    (allFrom_append (m := 100) (n := 1400) (k := 1500) (lo := 9301) (lo2 := 9401) h95c83
    (allFrom_append (m := 100) (n := 1300) (k := 1400) (lo := 9401) (lo2 := 9501) h95c84
    (allFrom_append (m := 100) (n := 1200) (k := 1300) (lo := 9501) (lo2 := 9601) h95c85
    (allFrom_append (m := 100) (n := 1100) (k := 1200) (lo := 9601) (lo2 := 9701) h95c86
    (allFrom_append (m := 100) (n := 1000) (k := 1100) (lo := 9701) (lo2 := 9801) h95c87
    (allFrom_append (m := 100) (n := 900) (k := 1000) (lo := 9801) (lo2 := 9901) h95c88
    (allFrom_append (m := 100) (n := 800) (k := 900) (lo := 9901) (lo2 := 10001) h95c89
    (allFrom_append (m := 100) (n := 700) (k := 800) (lo := 10001) (lo2 := 10101) h95c90
    (allFrom_append (m := 100) (n := 600) (k := 700) (lo := 10101) (lo2 := 10201) h95c91
    (allFrom_append (m := 100) (n := 500) (k := 600) (lo := 10201) (lo2 := 10301) h95c92
    (allFrom_append (m := 100) (n := 400) (k := 500) (lo := 10301) (lo2 := 10401) h95c93
    (allFrom_append (m := 100) (n := 300) (k := 400) (lo := 10401) (lo2 := 10501) h95c94
    (allFrom_append (m := 100) (n := 200) (k := 300) (lo := 10501) (lo2 := 10601) h95c95
    (allFrom_append (m := 100) (n := 100) (k := 200) (lo := 10601) (lo2 := 10701) h95c96
    h95c97 (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl)

end ColadaEngine.Percolator.KaniFM
