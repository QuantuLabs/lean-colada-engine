/-
  Kani harness 95: the kernel check `h95Check` (`FinalFMd.lean`) for the deposits of chunks
  0–48 (100 deposits each, from 1 001).
-/
import ColadaEngine.Percolator.Kani.FinalFMd

namespace ColadaEngine.Percolator.KaniFM
open ColadaEngine.Percolator ColadaEngine.Percolator.Kani
set_option Elab.async false

theorem h95c0 : allFrom (fun x => h95Check x.toNat) 1001 100 = true := by decide +kernel
theorem h95c1 : allFrom (fun x => h95Check x.toNat) 1101 100 = true := by decide +kernel
theorem h95c2 : allFrom (fun x => h95Check x.toNat) 1201 100 = true := by decide +kernel
theorem h95c3 : allFrom (fun x => h95Check x.toNat) 1301 100 = true := by decide +kernel
theorem h95c4 : allFrom (fun x => h95Check x.toNat) 1401 100 = true := by decide +kernel
theorem h95c5 : allFrom (fun x => h95Check x.toNat) 1501 100 = true := by decide +kernel
theorem h95c6 : allFrom (fun x => h95Check x.toNat) 1601 100 = true := by decide +kernel
theorem h95c7 : allFrom (fun x => h95Check x.toNat) 1701 100 = true := by decide +kernel
theorem h95c8 : allFrom (fun x => h95Check x.toNat) 1801 100 = true := by decide +kernel
theorem h95c9 : allFrom (fun x => h95Check x.toNat) 1901 100 = true := by decide +kernel
theorem h95c10 : allFrom (fun x => h95Check x.toNat) 2001 100 = true := by decide +kernel
theorem h95c11 : allFrom (fun x => h95Check x.toNat) 2101 100 = true := by decide +kernel
theorem h95c12 : allFrom (fun x => h95Check x.toNat) 2201 100 = true := by decide +kernel
theorem h95c13 : allFrom (fun x => h95Check x.toNat) 2301 100 = true := by decide +kernel
theorem h95c14 : allFrom (fun x => h95Check x.toNat) 2401 100 = true := by decide +kernel
theorem h95c15 : allFrom (fun x => h95Check x.toNat) 2501 100 = true := by decide +kernel
theorem h95c16 : allFrom (fun x => h95Check x.toNat) 2601 100 = true := by decide +kernel
theorem h95c17 : allFrom (fun x => h95Check x.toNat) 2701 100 = true := by decide +kernel
theorem h95c18 : allFrom (fun x => h95Check x.toNat) 2801 100 = true := by decide +kernel
theorem h95c19 : allFrom (fun x => h95Check x.toNat) 2901 100 = true := by decide +kernel
theorem h95c20 : allFrom (fun x => h95Check x.toNat) 3001 100 = true := by decide +kernel
theorem h95c21 : allFrom (fun x => h95Check x.toNat) 3101 100 = true := by decide +kernel
theorem h95c22 : allFrom (fun x => h95Check x.toNat) 3201 100 = true := by decide +kernel
theorem h95c23 : allFrom (fun x => h95Check x.toNat) 3301 100 = true := by decide +kernel
theorem h95c24 : allFrom (fun x => h95Check x.toNat) 3401 100 = true := by decide +kernel
theorem h95c25 : allFrom (fun x => h95Check x.toNat) 3501 100 = true := by decide +kernel
theorem h95c26 : allFrom (fun x => h95Check x.toNat) 3601 100 = true := by decide +kernel
theorem h95c27 : allFrom (fun x => h95Check x.toNat) 3701 100 = true := by decide +kernel
theorem h95c28 : allFrom (fun x => h95Check x.toNat) 3801 100 = true := by decide +kernel
theorem h95c29 : allFrom (fun x => h95Check x.toNat) 3901 100 = true := by decide +kernel
theorem h95c30 : allFrom (fun x => h95Check x.toNat) 4001 100 = true := by decide +kernel
theorem h95c31 : allFrom (fun x => h95Check x.toNat) 4101 100 = true := by decide +kernel
theorem h95c32 : allFrom (fun x => h95Check x.toNat) 4201 100 = true := by decide +kernel
theorem h95c33 : allFrom (fun x => h95Check x.toNat) 4301 100 = true := by decide +kernel
theorem h95c34 : allFrom (fun x => h95Check x.toNat) 4401 100 = true := by decide +kernel
theorem h95c35 : allFrom (fun x => h95Check x.toNat) 4501 100 = true := by decide +kernel
theorem h95c36 : allFrom (fun x => h95Check x.toNat) 4601 100 = true := by decide +kernel
theorem h95c37 : allFrom (fun x => h95Check x.toNat) 4701 100 = true := by decide +kernel
theorem h95c38 : allFrom (fun x => h95Check x.toNat) 4801 100 = true := by decide +kernel
theorem h95c39 : allFrom (fun x => h95Check x.toNat) 4901 100 = true := by decide +kernel
theorem h95c40 : allFrom (fun x => h95Check x.toNat) 5001 100 = true := by decide +kernel
theorem h95c41 : allFrom (fun x => h95Check x.toNat) 5101 100 = true := by decide +kernel
theorem h95c42 : allFrom (fun x => h95Check x.toNat) 5201 100 = true := by decide +kernel
theorem h95c43 : allFrom (fun x => h95Check x.toNat) 5301 100 = true := by decide +kernel
theorem h95c44 : allFrom (fun x => h95Check x.toNat) 5401 100 = true := by decide +kernel
theorem h95c45 : allFrom (fun x => h95Check x.toNat) 5501 100 = true := by decide +kernel
theorem h95c46 : allFrom (fun x => h95Check x.toNat) 5601 100 = true := by decide +kernel
theorem h95c47 : allFrom (fun x => h95Check x.toNat) 5701 100 = true := by decide +kernel
theorem h95c48 : allFrom (fun x => h95Check x.toNat) 5801 100 = true := by decide +kernel

/-- Deposits 1001 to 5900. -/
theorem h95f1 : allFrom (fun x => h95Check x.toNat) 1001 4900 = true :=
  (allFrom_append (m := 100) (n := 4800) (k := 4900) (lo := 1001) (lo2 := 1101) h95c0
    (allFrom_append (m := 100) (n := 4700) (k := 4800) (lo := 1101) (lo2 := 1201) h95c1
    (allFrom_append (m := 100) (n := 4600) (k := 4700) (lo := 1201) (lo2 := 1301) h95c2
    (allFrom_append (m := 100) (n := 4500) (k := 4600) (lo := 1301) (lo2 := 1401) h95c3
    (allFrom_append (m := 100) (n := 4400) (k := 4500) (lo := 1401) (lo2 := 1501) h95c4
    (allFrom_append (m := 100) (n := 4300) (k := 4400) (lo := 1501) (lo2 := 1601) h95c5
    (allFrom_append (m := 100) (n := 4200) (k := 4300) (lo := 1601) (lo2 := 1701) h95c6
    (allFrom_append (m := 100) (n := 4100) (k := 4200) (lo := 1701) (lo2 := 1801) h95c7
    (allFrom_append (m := 100) (n := 4000) (k := 4100) (lo := 1801) (lo2 := 1901) h95c8
    (allFrom_append (m := 100) (n := 3900) (k := 4000) (lo := 1901) (lo2 := 2001) h95c9
    (allFrom_append (m := 100) (n := 3800) (k := 3900) (lo := 2001) (lo2 := 2101) h95c10
    (allFrom_append (m := 100) (n := 3700) (k := 3800) (lo := 2101) (lo2 := 2201) h95c11
    (allFrom_append (m := 100) (n := 3600) (k := 3700) (lo := 2201) (lo2 := 2301) h95c12
    (allFrom_append (m := 100) (n := 3500) (k := 3600) (lo := 2301) (lo2 := 2401) h95c13
    (allFrom_append (m := 100) (n := 3400) (k := 3500) (lo := 2401) (lo2 := 2501) h95c14
    (allFrom_append (m := 100) (n := 3300) (k := 3400) (lo := 2501) (lo2 := 2601) h95c15
    (allFrom_append (m := 100) (n := 3200) (k := 3300) (lo := 2601) (lo2 := 2701) h95c16
    (allFrom_append (m := 100) (n := 3100) (k := 3200) (lo := 2701) (lo2 := 2801) h95c17
    (allFrom_append (m := 100) (n := 3000) (k := 3100) (lo := 2801) (lo2 := 2901) h95c18
    (allFrom_append (m := 100) (n := 2900) (k := 3000) (lo := 2901) (lo2 := 3001) h95c19
    (allFrom_append (m := 100) (n := 2800) (k := 2900) (lo := 3001) (lo2 := 3101) h95c20
    (allFrom_append (m := 100) (n := 2700) (k := 2800) (lo := 3101) (lo2 := 3201) h95c21
    (allFrom_append (m := 100) (n := 2600) (k := 2700) (lo := 3201) (lo2 := 3301) h95c22
    (allFrom_append (m := 100) (n := 2500) (k := 2600) (lo := 3301) (lo2 := 3401) h95c23
    (allFrom_append (m := 100) (n := 2400) (k := 2500) (lo := 3401) (lo2 := 3501) h95c24
    (allFrom_append (m := 100) (n := 2300) (k := 2400) (lo := 3501) (lo2 := 3601) h95c25
    (allFrom_append (m := 100) (n := 2200) (k := 2300) (lo := 3601) (lo2 := 3701) h95c26
    (allFrom_append (m := 100) (n := 2100) (k := 2200) (lo := 3701) (lo2 := 3801) h95c27
    (allFrom_append (m := 100) (n := 2000) (k := 2100) (lo := 3801) (lo2 := 3901) h95c28
    (allFrom_append (m := 100) (n := 1900) (k := 2000) (lo := 3901) (lo2 := 4001) h95c29
    (allFrom_append (m := 100) (n := 1800) (k := 1900) (lo := 4001) (lo2 := 4101) h95c30
    (allFrom_append (m := 100) (n := 1700) (k := 1800) (lo := 4101) (lo2 := 4201) h95c31
    (allFrom_append (m := 100) (n := 1600) (k := 1700) (lo := 4201) (lo2 := 4301) h95c32
    (allFrom_append (m := 100) (n := 1500) (k := 1600) (lo := 4301) (lo2 := 4401) h95c33
    (allFrom_append (m := 100) (n := 1400) (k := 1500) (lo := 4401) (lo2 := 4501) h95c34
    (allFrom_append (m := 100) (n := 1300) (k := 1400) (lo := 4501) (lo2 := 4601) h95c35
    (allFrom_append (m := 100) (n := 1200) (k := 1300) (lo := 4601) (lo2 := 4701) h95c36
    (allFrom_append (m := 100) (n := 1100) (k := 1200) (lo := 4701) (lo2 := 4801) h95c37
    (allFrom_append (m := 100) (n := 1000) (k := 1100) (lo := 4801) (lo2 := 4901) h95c38
    (allFrom_append (m := 100) (n := 900) (k := 1000) (lo := 4901) (lo2 := 5001) h95c39
    (allFrom_append (m := 100) (n := 800) (k := 900) (lo := 5001) (lo2 := 5101) h95c40
    (allFrom_append (m := 100) (n := 700) (k := 800) (lo := 5101) (lo2 := 5201) h95c41
    (allFrom_append (m := 100) (n := 600) (k := 700) (lo := 5201) (lo2 := 5301) h95c42
    (allFrom_append (m := 100) (n := 500) (k := 600) (lo := 5301) (lo2 := 5401) h95c43
    (allFrom_append (m := 100) (n := 400) (k := 500) (lo := 5401) (lo2 := 5501) h95c44
    (allFrom_append (m := 100) (n := 300) (k := 400) (lo := 5501) (lo2 := 5601) h95c45
    (allFrom_append (m := 100) (n := 200) (k := 300) (lo := 5601) (lo2 := 5701) h95c46
    (allFrom_append (m := 100) (n := 100) (k := 200) (lo := 5701) (lo2 := 5801) h95c47
    h95c48 (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl) (by decide) rfl)

end ColadaEngine.Percolator.KaniFM
