-- Adapted from hzyhhzy/laver-table-results, LaverLowerBounds/InitialTerms.lean.
import Q5Bounds.Q5.Lower.Atlas

namespace Q5Bounds.FiniteTable.FanSeed

variable {family : BinaryFamily} {m : Nat}

def a (s : FanSeed family m) := (family m).mul s.K s.K
def b (s : FanSeed family m) := (family m).mul s.K s.j
def c (s : FanSeed family m) := (family m).mul s.a s.b
def d (s : FanSeed family m) := (family m).mul s.c s.K
def e (s : FanSeed family m) := (family m).mul s.d s.j
def f (s : FanSeed family m) := (family m).mul s.e s.K
def alpha (s : FanSeed family m) := act family m s.e (s.points.point 4)
def beta (s : FanSeed family m) := act family m s.f (s.points.point 2)

structure TermData (s : FanSeed family m) : Prop where
  b_signature : signature m s.b = s.points.point 2
  b2 : act family m s.b (s.points.point 2) = s.points.point 3
  b3 : act family m s.b (s.points.point 3) = s.points.point 4
  b4 : act family m s.b (s.points.point 4) = s.points.point 5
  c_signature : signature m s.c = s.points.point 4
  d_signature : signature m s.d = s.points.point 0
  c5 : act family m s.c (s.points.point 5) = s.points.point 6
  d1 : act family m s.d (s.points.point 1) = s.points.point 3
  d2 : act family m s.d (s.points.point 2) = s.points.point 5
  d3 : act family m s.d (s.points.point 3) = s.points.point 6
  e_signature : signature m s.e = s.points.point 2
  e2 : act family m s.e (s.points.point 2) = s.points.point 3
  e3 : act family m s.e (s.points.point 3) = s.points.point 5
  e5 : act family m s.e (s.points.point 5) = s.points.point 6
  f_signature : signature m s.f = s.points.point 0
  f0 : act family m s.f (s.points.point 0) = s.points.point 3
  f1 : act family m s.f (s.points.point 1) = s.points.point 5
  f3 : act family m s.f (s.points.point 3) = s.alpha
  f5 : act family m s.f (s.points.point 5) = s.points.point 6
  five_lt_beta : s.points.point 5 < s.beta
  beta_lt_alpha : s.beta < s.alpha
  alpha_lt_six : s.alpha < s.points.point 6

theorem termData (s : FanSeed family m) : TermData s := by
  let t := s.points.point
  have k0 := s.K_image 0 (by decide)
  have k1 := s.K_image 1 (by decide)
  have k2 := s.K_image 2 (by decide)
  have k3 := s.K_image 3 (by decide)
  have k4 := s.K_image 4 (by decide)
  have j0 := s.j_image 0 (by decide)
  have j1 := s.j_image 1 (by decide)
  have j2 := s.j_image 2 (by decide)
  have lt {i j : Nat} (hij : i < j) (hj : j ≤ 8) : t i < t j := s.points.strict hij hj
  have t6cap : t 6 < m := s.points.below (by decide)
  have a2 : act family m s.a (t 2) = t 4 := (application_at family m s.K s.K k0 k0).trans k2
  have a3 : act family m s.a (t 3) = t 5 := (application_at family m s.K s.K k1 k1).trans k3
  have a4 : act family m s.a (t 4) = t 6 := (application_at family m s.K s.K k2 k2).trans k4
  have bsig : signature m s.b = t 2 := by change signature m ((family m).mul s.K s.j) = _; rw [signature_mul, s.j_signature]; exact k0
  have b2 : act family m s.b (t 2) = t 3 := (application_at family m s.K s.j k0 j0).trans k1
  have b3 : act family m s.b (t 3) = t 4 := (application_at family m s.K s.j k1 j1).trans k2
  have b4 : act family m s.b (t 4) = t 5 := (application_at family m s.K s.j k2 j2).trans k3
  have csig : signature m s.c = t 4 := by change signature m ((family m).mul s.a s.b) = _; rw [signature_mul, bsig]; exact a2
  have c4 : act family m s.c (t 4) = t 5 := (application_at family m s.a s.b a2 b2).trans a3
  have c5 : act family m s.c (t 5) = t 6 := (application_at family m s.a s.b a3 b3).trans a4
  have cfix {i : Nat} (hi : i < 4) : act family m s.c (t i) = t i :=
    fixes_below_signature family m s.c (t i) (by rw [csig]; exact lt hi (by decide))
  have dsig : signature m s.d = t 0 := by change signature m ((family m).mul s.c s.K) = _; rw [signature_mul, s.K_signature]; exact cfix (by decide)
  have d0 : act family m s.d (t 0) = t 2 := (application_at family m s.c s.K (cfix (by decide)) k0).trans (cfix (by decide))
  have d1 : act family m s.d (t 1) = t 3 := (application_at family m s.c s.K (cfix (by decide)) k1).trans (cfix (by decide))
  have d2 : act family m s.d (t 2) = t 5 := (application_at family m s.c s.K (cfix (by decide)) k2).trans c4
  have d3 : act family m s.d (t 3) = t 6 := (application_at family m s.c s.K (cfix (by decide)) k3).trans c5
  have esig : signature m s.e = t 2 := by change signature m ((family m).mul s.d s.j) = _; rw [signature_mul, s.j_signature]; exact d0
  have e2 : act family m s.e (t 2) = t 3 := (application_at family m s.d s.j d0 j0).trans d1
  have e3 : act family m s.e (t 3) = t 5 := (application_at family m s.d s.j d1 j1).trans d2
  have e5 : act family m s.e (t 5) = t 6 := (application_at family m s.d s.j d2 j2).trans d3
  have efix {i : Nat} (hi : i < 2) : act family m s.e (t i) = t i :=
    fixes_below_signature family m s.e (t i) (by rw [esig]; exact lt hi (by decide))
  have fsig : signature m s.f = t 0 := by change signature m ((family m).mul s.e s.K) = _; rw [signature_mul, s.K_signature]; exact efix (by decide)
  have f0 : act family m s.f (t 0) = t 3 := (application_at family m s.e s.K (efix (by decide)) k0).trans e2
  have f1 : act family m s.f (t 1) = t 5 := (application_at family m s.e s.K (efix (by decide)) k1).trans e3
  have f3 : act family m s.f (t 3) = s.alpha := application_at family m s.e s.K e2 k2
  have f5 : act family m s.f (t 5) = t 6 := (application_at family m s.e s.K e3 k3).trans e5
  have alpha6 : s.alpha < t 6 := by
    have he := act_strict_below_cap family m s.e (t 4) (t 5) (lt (by decide) (by decide)) (by omega)
    exact e5 ▸ he
  have betaAlpha : s.beta < s.alpha := by
    have he := act_strict_below_cap family m s.f (t 2) (t 3) (lt (by decide) (by decide)) (by omega)
    exact f3 ▸ he
  have fiveBeta : t 5 < s.beta := by
    have he := act_strict_below_cap family m s.f (t 1) (t 2) (lt (by decide) (by decide)) (by change s.beta < m; omega)
    exact f1 ▸ he
  exact ⟨bsig, b2, b3, b4, csig, dsig, c5, d1, d2, d3, esig, e2, e3, e5, fsig, f0, f1, f3, f5,
    fiveBeta, betaAlpha, alpha6⟩

end Q5Bounds.FiniteTable.FanSeed
