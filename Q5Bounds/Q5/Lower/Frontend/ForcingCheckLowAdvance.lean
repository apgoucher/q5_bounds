import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowStep
import Q5Bounds.Q5.Lower.Frontend.ForcingCheckLowDecode

/-! # Regularity and induction put every checked smaller ordinal in the first level -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit (depth depth_rename depth_and depth_ex)
open GraphKit.Orders (regularF inLevelF dep_in)
open Force (Pf K T N checkAt pad get ap carry comp)
open SetArithmetic (rename two three)
open Order.Compose Order.Compose.Joint
open Decide
open Line.Ground (inductionF progressiveF beforeF depth_induction)
open private Line.rename_and Line.rename_ex Line.rename_comp
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m e : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {f : Fin n → Fin m} {κ L b s u v z d j t x y A C R h g k U : Fin n}

open Q5Bounds.Frontend.SetProof.Order (added extra)
open Foundation (close reopenAt)
open DecoderArithmetic.Values (closedMap)
open Search.Reflection.Operation.Forward.Joint.Live (requestOf)

def allChecks (d L : Fin n) := HF.Formula.all ((checkAt 0 d.succ).imp (.mem 0 L.succ))

theorem allDepth (d L : Fin n) : depth (allChecks d L) ≤ 51 := by
  simp only [allChecks,depth,CheckSeparation.checkHeight]
  decide

theorem renAll (f : Fin n → Fin m) (d L : Fin n) :
    rename f (allChecks d L) = allChecks (f d) (f L) := by
  simp only [allChecks,rename,renCheck]
  rfl

private theorem Band.all (a : Band Γ d κ L R C A h s k U) :
    Pf Γ (allChecks d L) (2^100+2042) := by
  let P := checkAt 0 d.succ
  have p := (a.map (added P Γ)).low (t:=0) (get List.mem_cons_self)
  exact (done p).imp.all (small (allDepth ..))

private theorem grow (a : Stage Γ d κ L) (r : Table Γ R C A d κ)
    (lev : Pf Γ (level d U) 24) (rule : Hit Γ (Search.Reflection.Operation.Forward.Joint.Live.clause R U κ h) 24)
    (hk : Pf Γ (.mem h κ) 24) :
    Pf Γ (allChecks d L) (2^100+2138) := by
  let P := andF (.mem h.succ 0) (.mem 0 κ.succ)
  let Q := andF (.mem 1 0) (.mem 0 κ.succ.succ)
  have i := added P Γ
  have j := added Q (P :: Γ.map (rename Fin.succ))
  have g := comp i j
  have t := a.frame.limit hk
  have v := (a.map i).frame.limit t.opened.right.pf
  have l := carry g lev
  rw [renLevel] at l
  have b : Band (Q :: (P :: Γ.map (rename Fin.succ)).map (rename Fin.succ))
      d.succ.succ κ.succ.succ L.succ.succ R.succ.succ C.succ.succ
      A.succ.succ h.succ.succ 1 0 U.succ.succ :=
    ⟨a.map g,r.map g,l,rule.map g,carry g hk,carry j t.opened.right.pf,
      v.opened.right.pf,carry j t.opened.left.pf,v.opened.left.pf⟩
  refine t.elim (e:=2^100+2090) ?_ (small (allDepth ..))
  rw [renAll]
  refine v.elim (e:=2^100+2042) ?_
  rw [renAll]
  exact done b.all

theorem byRegular (a : Stage Γ d κ L) (r : Table Γ R C A d κ)
    (o : Ordinals.Inputs Γ) (ch : CheckUnique.Small Γ) :
    Pf Γ (allChecks d L) (T+2145) := by
  let P := andF (level d.succ 0) (Search.Reflection.Operation.Forward.Joint.Live.test 0 κ.succ)
  let Q := andF (.mem 0 κ.succ.succ) (Search.Reflection.Operation.Forward.Joint.Live.clause R.succ.succ 1 κ.succ.succ 0)
  have i := added P Γ
  have j := added Q (P :: Γ.map (rename Fin.succ))
  have e := comp i j
  have u := requestOf a.frame a.dk
  have f := functionalTable o ch a.frame.reg r.law
  have m := u.opened.right.atSlot R.succ
  rw [rename,Search.Reflection.Operation.Forward.Joint.Live.bound,
    Line.rename_comp,SetArithmetic.three_map] at m
  have b : Hit (P :: Γ.map (rename Fin.succ)) (ex Q) (T+2049) :=
    m.ap (carry i f)
  have l := carry j u.opened.left.pf
  rw [renLevel] at l
  have k := grow (a.map e) (r.map e) l b.opened.right b.opened.left.pf
  refine u.elim (e:=T+2097) ?_ (small (allDepth ..))
  rw [renAll]
  refine b.elim (e:=2^100+2138) ?_
  rw [renAll]
  exact done k

structure Basis (Γ : List (HF.Formula n)) : Prop where
  ords : Ordinals.Inputs Γ
  unique : CheckUnique.Small Γ
  pair : Order.pairLaw n ∈ Γ
  power : Order.closed n powerLaw ∈ Γ
  sep : Order.closed n (PathSeparate.sepF tableP) ∈ Γ
  leastLaw : Order.closed n (close (inductionF leastP)) ∈ Γ
  lowLaw : Order.closed n (close (inductionF lowP)) ∈ Γ

theorem Basis.map (h : Basis Γ) (i : Force.extend f Γ Δ) : Basis Δ :=
  ⟨h.ords.map i,CheckUnique.Small.map h.unique i,Graph.carryPair i h.pair,closedMap i h.power,
    closedMap i h.sep,closedMap i h.leastLaw,closedMap i h.lowLaw⟩

theorem advance (p : Basis Γ) (a : CheckRank.Frame Γ κ L)
    (old : Pf Γ (previous d κ L) 0) (dk : Pf Γ (.mem d κ) 0) :
    Pf Γ (allChecks d L) (T+2289) := by
  have t : Stage Γ d κ L := ⟨a,p.pair,p.leastLaw,pad dk (by decide),old⟩
  apply pad (withTable (e:=T+2145) p.power p.sep d κ (small (allDepth d L)) ?_) (by decide)
  intro m Δ f i R C A r
  rw [renAll]
  exact byRegular (t.map i) r (p.ords.map i) (CheckUnique.Small.map p.unique i)

def low (κ L : Fin n) := HF.Formula.all (claim 0 κ.succ L.succ)

/-- Every check of a member of κ belongs to its level L. -/
theorem derive (p : Basis Γ) (a : CheckRank.Frame Γ κ L) :
    Pf Γ (low κ L) (T+2298) := by
  let P := previous 0 κ.succ L.succ
  let Q := HF.Formula.mem 0 κ.succ
  have i : Force.extend Fin.succ Γ (Q :: P :: Γ.map (rename Fin.succ)) :=
    fun _ r => .tail _ (.tail _ (List.mem_map_of_mem r))
  have v := advance (p.map i) (a.map i) (d:=0)
    (get (.tail _ List.mem_cons_self)) (get List.mem_cons_self)
  have j := previousDepth 0 κ.succ L.succ
  have k := allDepth 0 L.succ
  have g : Pf Γ (.all (P.imp (claim 0 κ.succ L.succ))) (T+2297) :=
    (done v).imp.imp.all (by simp only [P,Q,depth]; omega)
  have q := reopenAt (p:=inductionF lowP) (two κ L)
    (by rw [depth_induction,lowP]; have w := claimDepth (0 : Fin 3) 1 2; omega) p.lowLaw
  simp only [lowP,inductionF,progressiveF,beforeF,rename,renClaim] at q
  have r : Pf Γ ((HF.Formula.all (P.imp (claim 0 κ.succ L.succ))).imp (low κ L)) 4 := q
  exact ap r g

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead.CheckLow
end
