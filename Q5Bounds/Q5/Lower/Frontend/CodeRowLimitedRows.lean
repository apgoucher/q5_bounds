import Q5Bounds.Q5.Lower.Frontend.CodeRowLimitedCap

/-! Produce all eight intermediate values of the strict polynomial
bound by numerical totality. Each output slot remains available, so
the same values can construct its term graph and prove its inequality. -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction DecoderArithmetic
open Source.Forcing.Arithmetic (prodF)
open AddSeed (Pf pad)
open Values (Data pick pickSucc mulSize addSize num relMap)
open GraphKit (depth depth_rename)
open SetArithmetic (rename)
open private Line.rename_comp from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n d : Nat} {Γ : List (HF.Formula n)}
  {X Y p q : Fin n} {T : HF.Formula n}

private theorem squares (A : Data Γ) (nx : Pf Γ (number X) 512) (ny : Pf Γ (number Y) 512)
    (sm : depth T ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {xx yy p : Fin m}, Pf Δ (prodF (f X) (f X) xx) 24 → Pf Δ (prodF (f Y) (f Y) yy) 24 →
      Pf Δ (plus xx yy p) 24 → Pf Δ (number p) 24 → Pf Δ (rename f T) d) :
    Pf Γ T (d+9000) := by
  refine pad (pick (e:=d+6000) mulSize (A.mulAt nx nx) sm ?_) (by omega)
  intro m Δ f i xx nxx a
  have ny' := num i ny
  refine pad (pick (e:=d+3000) mulSize ((A.map i).mulAt ny' ny')
    (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro m' Θ g j yy nyy b
  rw [Line.rename_comp]
  have h := Force.comp i j
  refine pad (pick (e:=d) addSize ((A.map h).sum (pad (num j nxx) (by decide)) (pad nyy (by decide)))
    (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro m'' Ξ r k p np c
  rw [Line.rename_comp]
  have a' := relMap (Force.comp j k) a
  have b' := relMap k b
  exact use (Force.comp h k) (xx:=r (g xx)) (yy:=r yy) (p:=p) a' b' c np

private theorem mixed (A : Data Γ) (nx : Pf Γ (number X) 512) (ny : Pf Γ (number Y) 512)
    (sm : depth T ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {xy u q : Fin m}, Pf Δ (prodF (f X) (f Y) xy) 24 → Pf Δ (plus (f X) (f Y) u) 24 →
      Pf Δ (plus xy u q) 24 → Pf Δ (number q) 24 → Pf Δ (rename f T) d) :
    Pf Γ T (d+9000) := by
  refine pad (pick (e:=d+6000) mulSize (A.mulAt nx ny) sm ?_) (by omega)
  intro m Δ f i xy nxy a
  refine pad (pick (e:=d+3000) addSize ((A.map i).sum (num i nx) (num i ny))
    (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro m' Θ g j u nu b
  rw [Line.rename_comp]
  have h := Force.comp i j
  refine pad (pick (e:=d) addSize ((A.map h).sum (pad (num j nxy) (by decide)) (pad nu (by decide)))
    (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro m'' Ξ r k q nq c
  rw [Line.rename_comp]
  have a' := relMap (Force.comp j k) a
  have b' := relMap k b
  exact use (Force.comp h k) (xy:=r (g xy)) (u:=r u) (q:=q) a' b' c nq

private theorem total (A : Data Γ) (np : Pf Γ (number p) 24) (nq : Pf Γ (number q) 24)
    (sm : depth T ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {r c : Fin m}, Pf Δ (plus (f p) (f q) r) 24 → Pf Δ (successor r c) 24 →
      Pf Δ (number c) 512 → Pf Δ (rename f T) d) :
    Pf Γ T (d+6000) := by
  refine pad (pick (e:=d+3000) addSize (A.sum (pad np (by decide)) (pad nq (by decide))) sm ?_) (by omega)
  intro m Δ f i r nr a
  refine pad (pickSucc (e:=d) (A.map i) (pad nr (by decide))
    (by rw [depth_rename]; exact sm) ?_) (by omega)
  intro m' Θ g j c nc b
  rw [Line.rename_comp]
  have a' := relMap j a
  exact use (Force.comp i j) (r:=g r) (c:=c) a' b (pad nc (by decide))

theorem rows (A : Data Γ) (nx : Pf Γ (number X) 512) (ny : Pf Γ (number Y) 512)
    (sm : depth T ≤ 4000)
    (use : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
      ∀ {xx yy xy p u q r c : Fin m}, Pf Δ (prodF (f X) (f X) xx) 24 →
      Pf Δ (prodF (f Y) (f Y) yy) 24 → Pf Δ (prodF (f X) (f Y) xy) 24 →
      Pf Δ (plus xx yy p) 24 → Pf Δ (plus (f X) (f Y) u) 24 → Pf Δ (plus xy u q) 24 →
      Pf Δ (plus p q r) 24 → Pf Δ (successor r c) 24 → Pf Δ (number c) 512 → Pf Δ (rename f T) d) :
    Pf Γ T (d+24000) := by
  refine squares (d:=d+15000) A nx ny sm ?_
  intro m Δ f i xx yy p a b p' np
  refine mixed (d:=d+6000) (A.map i) (num i nx) (num i ny) (by rw [depth_rename]; exact sm) ?_
  intro m' Θ g j xy u q v u' q' nq
  rw [Line.rename_comp]
  have h := Force.comp i j
  refine total (d:=d) (A.map h) (num j np) nq (by rw [depth_rename]; exact sm) ?_
  intro m'' Ξ l k r c r' c' nc
  rw [Line.rename_comp]
  have jk := Force.comp j k
  have a' := Unpair.prodMap jk a
  have b' := Unpair.prodMap jk b
  have v' := Unpair.prodMap k v
  have w := Unpair.plusMap jk p'
  have t := Unpair.plusMap k u'
  have z := Unpair.plusMap k q'
  exact use (Force.comp h k) (xx:=l (g xx)) (yy:=l (g yy)) (xy:=l xy) (p:=l (g p))
    (u:=l u) (q:=l q) (r:=r) (c:=c) a' b' v' w t z r' c' nc

end Q5Bounds.Frontend.SetProof.Row.Rejection.Probe.Cap
end
