import Q5Bounds.Q5.Lower.Frontend.ClassCost
import Q5Bounds.Q5.Lower.Frontend.SourceReplay
import Q5Bounds.Q5.Lower.Frontend.Uniform

/-! # Induction on a guarded code with arbitrary parameters

Every child supplies two facts. It is hereditary, and the induction
predicate holds there. This permits a step to use the guard at the
current node and at any smaller node.
-/
namespace Q5Bounds.Frontend.CodeInduction
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive
open Source (Deduction)
open Proof
open RawAccessibleNames (guard)
variable {F : Ctx} {Γ : Assumptions F} {k : Nat}

abbrev top {s : Kind} : Expr (s :: F) s := .fvar .here
abbrev H (F : Ctx) := guard (top (F := F))
abbrev edgeTo (F : Ctx) : Form (.raw :: .raw :: F) := member top (.fvar (.there .here))

def node (p : Form (.raw :: F)) := (H F).conj p

open private LaverWA0.RawAccessibleNames.progressive from Q5Bounds.Compiler.Heredity
private abbrev law (C : Cls F) := LaverWA0.RawAccessibleNames.progressive C

theorem makeGuard_cost :
    Deduction (children (H F) :: liftHyps .raw Γ) (H F) 32 24 := by
  let Q := (law (top (F := Kind.raw :: F))).imp
    (belongs (.fvar (.there .here)) top)
  let Δ := law (top (F := Kind.raw :: F)) ::
    liftHyps .cls (children (H F) :: liftHyps .raw Γ)
  let c : Proof Δ (law top) := .hyp .here
  let r : Form (.raw :: .cls :: .raw :: F) :=
    member top (.fvar (.there (.there .here)))
  let Ξ := r :: liftHyps .raw Δ
  let w : Proof Ξ (r.imp (H (.cls :: .raw :: F))) :=
    allEHere (p := r.imp (H (.cls :: .raw :: F))) (.hyp (.there (.there .here)))
  have wr : w.rank = 16 := by
    unfold w
    erw [rank_allEHere,rank]
    rfl
  have wh : w.height = 1 := by
    unfold w
    erw [height_allEHere,height]
  let g : Proof Ξ (guard top) := w.mp (.hyp .here)
  let pre := g.allEBound (.fvar (.there .here))
  have pr : pre.rank = 16 := by
    rw [show pre.rank = _ from rank_allEBound g (.fvar (.there .here))]
    change max (max 0 w.rank) 12 = 16
    rw [wr]; decide
  have ph : pre.height = 3 := by
    rw [show pre.height = _ from height_allEBound g (.fvar (.there .here))]
    change max 0 w.height + 1 + 1 = 3
    rw [wh]; decide
  let v := c.allEBound (.fvar (.there .here))
  have vr : v.rank ≤ 16 := by
    rw [show v.rank = _ from rank_allEBound c (.fvar (.there .here))]
    exact (by decide : 9 ≤ 16)
  have vh : v.height = 1 := height_allEBound c _
  let u : Proof Δ ((r.imp (belongs top (.fvar (.there .here)))).forallFreeTop .raw) :=
    .allI (.intro (.mp pre (.hyp (.there .here))))
  refine ⟨.allI (p := Q) (.intro (.mp v u)),?_,?_⟩
  · have ur : u.rank ≤ 16 := by
      change max (max (max 0 pre.rank) 3) 5 ≤ 16
      omega
    change max (max (max u.rank v.rank) 9) 11 ≤ 32
    omega
  · have uh : u.height ≤ 8 := by
      change max 0 pre.height + 1 + 1 + 1 ≤ 8
      omega
    change max u.height v.height + 1 + 1 + 1 ≤ 24
    omega

/-- The child hypotheses are used at their original addresses by
specialising at the new member before projecting its guard. -/
theorem childGuards (p : Form (.raw :: F)) (hp : formulaRank p ≤ k) :
    Deduction (children (node p) :: liftHyps .raw Γ) (children (H F)) (k+32) 6 := by
  let q := (edgeTo F).imp (underParam .raw (node p))
  let w : Proof (edgeTo F :: liftHyps .raw (children (node p) :: liftHyps .raw Γ)) q :=
    allEHere (p := q) (.hyp (.there .here))
  refine ⟨.allI (p := (edgeTo F).imp (underParam .raw (H F))) (.intro
    (.left (q := underParam .raw p) (.mp w (.hyp .here)))),?_,?_⟩
  · simp only [w,Proof.rank,rank_left]
    erw [rank_allEHere]
    simp only [q,Proof.rank,rank_children,formulaRank,rank_underParam,edgeTo,member,H,rank_guard]
    omega
  · simp only [w,Proof.height,height_left]
    erw [height_allEHere,Proof.height]
    decide

abbrev scope (Γ : Assumptions F) (p : Form (.raw :: F)) :=
  H F :: children (node p) :: liftHyps .raw Γ

theorem strong (p : Form (.raw :: F)) (hp : formulaRank p ≤ k)
    (step : Deduction (scope Γ p) p k k) :
    Deduction Γ (hereditary (node p)) (k + 2 * F.length + 64)
      (k + 2 * F.length + Γ.length + 64) := by
  obtain ⟨g,gr,gh⟩ := makeGuard_cost (F := F) (Γ := Γ)
  obtain ⟨c,cr,ch⟩ := childGuards (Γ := Γ) p hp
  obtain ⟨d,dr,dh⟩ := step
  let Q := children (node p)
  let guardProof := ((Proof.intro g).weaken Q).mp c
  let a : Proof (scope Γ p) (node p) := .andI (.hyp .here) d
  let b : Proof Γ (progressive (node p)) :=
    .allI (.intro (guardProof.cut a))
  have ar : a.rank ≤ k + 32 := by
    unfold a
    erw [rank_andI,rank]
    simp only [H,formulaRank,rank_guard]
    omega
  have ah : a.height ≤ k + 3 := by
    unfold a
    erw [height_andI,height]
    omega
  have v := rank_hereditaryInduction (Γ := Γ) (node p)
  refine ⟨.mp (.hereditaryInduction (node p)) b,?_,?_⟩
  · rw [Proof.rank]
    refine max_le ?_ (v.trans ?_)
    · simp only [b,rank_cut,guardProof,Proof.rank,rank_progressive]
      simp only [formulaRank,rank_children,H,node,rank_guard]
      simp only [max_le_iff]
      repeat' apply And.intro
      all_goals first | exact (le_trans ar (by omega)) | exact (le_trans cr (by omega)) | omega
    · simp only [node,H,formulaRank,rank_guard]
      omega
  · simp only [b,height_cut,guardProof,Proof.height,height_hereditaryInduction]
    omega

end Q5Bounds.Frontend.CodeInduction
