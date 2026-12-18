import Q5Bounds.Q5.Lower.Frontend.CodeRowShiftExtend
import Q5Bounds.Q5.Lower.Frontend.CodeRowUnaryLookupInsert
import Q5Bounds.Q5.Lower.Frontend.CodeRowTermInductBase
import Q5Bounds.Q5.Lower.Frontend.CodeAddSeedPair

/-! # Adjoining to a live finite graph -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open SetArithmetic (rename)
open GraphKit (depth depth_ex depth_and depth_rename)
open Strong (Pf pad ap fit room get)
open DecoderLookup (orderedDepth entryDepth)
open Search.Reflection.Operation.Forward.Joint (adjoinF insertAt)
open private Line.rename_and Line.rename_comp Line.rename_ex Line.rename_or
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {P : HF.Formula n}
  {g p v U b x y a w : Fin n}

open Superhuge (subset both)
open HistoryAgreement.Graph (Ground)
open private Line.powersF Line.commonF Line.downF 
  from Q5Bounds.Q5.Lower.Frontend.CodeRegion
open private Strong.narrow from Q5Bounds.Q5.Lower.Frontend.CodeStrongAgreement

def powerLaw (p b : Fin n) := HF.Formula.all (both (.mem 0 b.succ) (subset 0 p.succ))

private theorem parts (G : Ground Γ U) :
    Pf Γ (rename (fun _ => U) Line.downF) 144 ∧
    Pf Γ (rename (fun _ => U) Line.powersF) 168 ∧
    Pf Γ (rename (fun _ => U) Line.commonF) 192 := by
  have r := G.site.region
  have hs : depth (rename (fun _ => U) Line.regionF) ≤ 800 :=
    (depth_rename ..).le.trans Line.region_depth
  rw [Line.regionF,Line.rename_and,Line.rename_and,Line.rename_and] at r hs
  obtain ⟨h,a⟩ := Strong.narrow _ r hs
  obtain ⟨k,c⟩ := Strong.narrow _ h a
  exact ⟨r.left (fit (by omega)),h.left (fit (by omega)),k.left (fit (by omega))⟩

theorem lower (G : Ground Γ U) (l : Pf Γ (.mem b U) 24)
    (q : Pf Γ (.mem p b) d) : Pf Γ (.mem p U) (max 149 d + 1) := by
  have j : Pf Γ (.imp (.mem b U) (.imp (.mem p b) (.mem p U))) 148 :=
    (((parts G).1.allE b).allE p).enlarge (of_decide_eq_true rfl) le_rfl
  exact ap (ap j l) q

theorem withPower (G : Ground Γ U) (l : Pf Γ (.mem p U) 8192) (small : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b, Pf Δ (.mem b (f U)) 24 →
      Pf Δ (powerLaw (f p) b) 24 → Pf Δ (rename f P) d) :
    Pf Γ P (max 8193 d + 48) := by
  let A := andF (.mem 0 U.succ) (powerLaw p.succ 0)
  have g : Pf Γ (.imp (.mem p U) (ex A)) 170 :=
    ((parts G).2.1.allE p).enlarge (of_decide_eq_true rfl) le_rfl
  have r : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  have s : price A ≤ Strong.K := of_decide_eq_true rfl
  exact (ap g l).exE (q:=P) (body (Strong.bind Γ A) 0 (r.left s) (r.right s))
    (of_decide_eq_true rfl) (room (small.trans (by decide)))

theorem withCommon (G : Ground Γ U) (l : Pf Γ (.mem p U) 8192) (r : Pf Γ (.mem g U) 8192)
    (small : depth P ≤ 1000)
    (body : ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m},
      Force.extend f Γ Δ → ∀ b, Pf Δ (.mem b (f U)) 24 →
      Pf Δ (subset (f p) b) 48 → Pf Δ (subset (f g) b) 48 → Pf Δ (rename f P) d) :
    Pf Γ P (max 8194 d + 48) := by
  let B := andF (subset p.succ 0) (subset g.succ 0)
  let A := andF (.mem 0 U.succ) B
  have t := ((parts G).2.2.allE p)
  have k : Pf Γ (.imp (.mem p U) (.imp (.mem g U) (ex A))) 196 :=
    (t.allE g).enlarge (of_decide_eq_true rfl) le_rfl
  have m : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  have s : price A ≤ Strong.K := of_decide_eq_true rfl
  have u : price B ≤ Strong.K := of_decide_eq_true rfl
  exact (ap (ap k l) r).exE (q:=P)
    (body (Strong.bind Γ A) 0 (m.left s) ((m.right s).left u) ((m.right s).right u))
    (of_decide_eq_true rfl) (room (small.trans (by decide)))

theorem contains (q : Pf Γ (powerLaw p b) 24) (x : Fin n) :
    Pf Γ (both (.mem x b) (subset x p)) 26 :=
  (q.allE x).enlarge (of_decide_eq_true rfl) le_rfl

theorem subsetLive (G : Ground Γ U) (l : Pf Γ (.mem b U) 24)
    (q : Pf Γ (subset p b) 2048) : Pf Γ (.mem p U) 9000 := by
  refine pad (withPower (P:=.mem p U) (d:=2100) G (pad l (by decide))
    (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f j v live h
  have w : Pf Δ (subset (f p) (f b)) 2048 := Strong.carry j q
  exact pad (lower (G.map j) live (ap ((contains h (f p)).right (of_decide_eq_true rfl)) w))
    (by decide)

private theorem subsetSelf (p : Fin n) : Pf Γ (subset p p) 16 := by
  have t : Pf (.mem 0 p.succ :: Γ.map (rename Fin.succ)) (.mem 0 p.succ) 0 :=
    get List.mem_cons_self
  exact t.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem subMove (i : Pf Γ (subset a b) 48) (k : Pf Γ (.mem x a) d) :
    Pf Γ (.mem x b) (max 50 d + 1) :=
  ap ((i.allE x).enlarge (of_decide_eq_true rfl) le_rfl) k

private theorem subAdjoin (E : Order.EqEnv Γ) (m : Pf Γ (insertAt g p v) 0)
    (s : Pf Γ (subset g b) 48) (l : Pf Γ (.mem p b) 100) :
    Pf Γ (subset v b) 2048 := by
  let A := HF.Formula.mem 0 v.succ
  let H := A :: Γ.map (rename Fin.succ)
  have e : Force.extend Fin.succ Γ H := Strong.bind Γ A
  have k : Pf H (insertAt g.succ p.succ v.succ) 0 := Strong.carry e m
  let D := orF (.mem 0 g.succ) (.eq 0 p.succ)
  have i : Pf H D 27 := ap ((member k 0).left (of_decide_eq_true rfl))
    (get (d:=0) List.mem_cons_self)
  have u : Pf H (.mem 0 b.succ) 1800 := by
    refine pad ((Rejection.Trail.Native.casesAt (P:=.mem 0 g.succ) (R:=.eq 0 p.succ)
      (Q:=.mem 0 b.succ) (d:=1200) (get (Γ:=D :: H) List.mem_cons_self)
      (of_decide_eq_true rfl) (of_decide_eq_true rfl) ?_ ?_).inlineProof i) (by decide)
    · let j := Force.comp (Force.comp e (Force.addContext H D))
        (Force.addContext (D :: H) (.mem 0 g.succ))
      exact pad (subMove (a:=g.succ) (b:=b.succ) (Strong.carry j s)
        (get (p:=.mem 0 g.succ) (d:=0) List.mem_cons_self)) (by decide)
    · let j := Force.comp (Force.comp e (Force.addContext H D))
        (Force.addContext (D :: H) (.eq 0 p.succ))
      have q : Pf (.eq 0 p.succ :: D :: H) (.eq 0 p.succ) 0 := get List.mem_cons_self
      have N := E.map j
      have y := Order.AtRank.mem (by decide) N (Order.AtRank.symm (by decide) N q)
        (Order.AtRank.refl (by decide) N b.succ)
      exact pad (ap y (Strong.carry j l)) (by decide)
  exact u.impI.allI.enlarge (of_decide_eq_true rfl) (by decide)

theorem adjoinLive (G : Ground Γ U) (lg : Pf Γ (.mem g U) 8192)
    (lp : Pf Γ (.mem p U) 8192) (k : Pf Γ (insertAt g p v) 0) :
    Pf Γ (.mem v U) 10000 := by
  refine pad (withPower G lp (P:=.mem v U) (d:=9300) (of_decide_eq_true rfl) ?_) (by decide)
  intro m Δ f j w live h
  have t := ap ((contains h (f p)).right (of_decide_eq_true rfl)) (subsetSelf _)
  refine pad (withCommon (G.map j) (Strong.carry j lg) (pad live (by decide))
    (P:=.mem (f v) (f U)) (d:=9000) (of_decide_eq_true rfl) ?_) (by decide)
  intro r Θ u z b lb sg sw
  have e := Force.comp j z
  have k' : Pf Θ (insertAt (u (f g)) (u (f p)) (u (f v))) 0 := Strong.carry e k
  exact subsetLive (G.map e) lb (subAdjoin (G.site.eq.map e) k' sg
    (pad (subMove sw (Strong.carry z t)) (by decide)))

end Q5Bounds.Frontend.SetProof.Row.Unary.Lookup
end
