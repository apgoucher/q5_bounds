import Q5Bounds.Q5.Lower.Frontend.CodeInitialExclusionLocal
import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyDCWitness

/-! # Opening the eight witnesses of a localized failure

The two order tables are chosen by the container. The later contradiction
therefore has to work with arbitrary tables satisfying the displayed
descriptions. Both names have the very same low bounding set.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
open Q5Bounds.Q5 Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open GraphKit
open SetArithmetic (rename two three)
open Force (Pf get ap pad carry comp)
open Measure.Pinned (binary)
open Source.Forcing.Realize.Critical (container)
open Hierarchy.FirstHead (bad forced renameForced matrix witness witnessDepth matrixDepth)
open Prepared (telescope shiftSlots telescopeDepth openBlock)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
variable {n m r d e : Nat} {Γ : List (HF.Formula n)}
  {E W R L Y κ l : Fin n}

structure LocalFailure (Γ : List (HF.Formula n)) (W κ p t η r x C D T : Fin n) : Prop where
  low : Pf Γ (.mem T W) 24
  carrier : Pf Γ (rename (two C κ) (Orders.setF Orders.carrierF)) 24
  order : Pf Γ (rename (two D κ) (Orders.setF Orders.edgeF)) 48
  rule : Pf Γ (.mem r T) 24
  range : Pf Γ (.mem x T) 48
  shorter : Pf Γ (.mem η κ) 72
  valid : Pf Γ (.mem p C) 96
  check : Pf Γ (rename (three t η η) Checks.formula) 120
  failure : Pf Γ (forced p C D r x t) 120

def Contradiction (Γ : List (HF.Formula n)) (W κ : Fin n) (d : Nat) : Prop :=
  ∀ {m} {Δ : List (HF.Formula m)} {f : Fin n → Fin m}, Force.extend f Γ Δ →
    ∀ p t η r x C D T, LocalFailure Δ (f W) (f κ) p t η r x C D T → Pf Δ .bot d

private def slots (f : Fin r → Fin n) : (m : Nat) → Fin (r+m) → Fin (n+m)
  | 0 => f
  | m+1 => Fin.cases 0 (Fin.succ ∘ slots f m)

private theorem renamed (f : Fin r → Fin n) (m : Nat) (P : HF.Formula (r+m)) :
    rename f (telescope r m P) = telescope n m (rename (slots f m) P) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [telescope,ih,Line.rename_ex,telescope,slots]; rfl

private theorem unpack (m : Nat) (f : Fin r → Fin n) (P : HF.Formula (r+m))
    (size : depth (telescope r m P) ≤ 620) (h : Pf Γ (rename f (telescope r m P)) e)
    (body : ∀ {Δ : List (HF.Formula (n+m))}, Force.extend (shiftSlots n m) Γ Δ →
      Pf Δ (rename (slots f m) P) 0 → Pf Δ .bot d) : Pf Γ .bot (max e (d+m*48)+3) := by
  rw [renamed] at h
  exact openBlock (v:=.bot) h
    (body (fun _ i => .tail _ (List.mem_map_of_mem i)) (get List.mem_cons_self))
    (fitsGap (by rw [telescopeDepth,depth_rename]; rw [telescopeDepth] at size; omega))
    (of_decide_eq_true rfl)

private structure Row (Γ : List (HF.Formula n)) (P : HF.Formula n) (d : Nat) : Prop where
  pf : Pf Γ P d
  size : depth P ≤ 700

private theorem Row.split {P Q : HF.Formula n} (p : Row Γ (andF P Q) d) :
    Pf Γ P (d+24) ∧ Row Γ Q (d+24) := by
  have h := p.size
  have b := capGap (h.trans (by decide))
  rw [depth_and] at h
  exact ⟨p.pf.left b, p.pf.right b, by omega⟩

private theorem unpackMatrix {C D T : Fin n}
    (h : Pf Γ (rename (Fin.cases C (Fin.cases D (two T κ))) (telescope 4 5 matrix)) 48)
    (low : Pf Γ (.mem T W) 24)
    (carrier : Pf Γ (rename (two C κ) (Orders.setF Orders.carrierF)) 24)
    (order : Pf Γ (rename (two D κ) (Orders.setF Orders.edgeF)) 48)
    (body : Contradiction Γ W κ d) : Pf Γ .bot (d+243) := by
  refine pad (unpack (d:=d) 5 _ matrix (matrixDepth.trans (by decide)) h ?_) (by omega)
  intro Δ j rest
  have data : Row Δ _ 0 := ⟨rest,by
    have b := matrixDepth
    rw [telescopeDepth] at b
    rw [depth_rename]
    omega⟩
  rw [matrix,Line.rename_and,Line.rename_and,Line.rename_and,Line.rename_and,
    Line.rename_and,Line.rename_comp,SetArithmetic.three_map,renameForced] at data
  obtain ⟨hr,g⟩ := data.split
  obtain ⟨hx,g⟩ := g.split
  obtain ⟨hi,g⟩ := g.split
  obtain ⟨hp,g⟩ := g.split
  obtain ⟨ht,g⟩ := g.split
  have c := carry j carrier
  have r := carry j order
  rw [Line.rename_comp,SetArithmetic.two_map] at c r
  exact body j 0 1 2 3 4 (shiftSlots n 5 C) (shiftSlots n 5 D) (shiftSlots n 5 T)
    ⟨carry j low,c,r,hr,hx,hi,hp,ht,g.pf⟩

private theorem unpackTables {T : Fin n} (low : Pf Γ (.mem T W) 24)
    (h : Pf Γ (binary container T κ) 24)
    (body : Contradiction Γ W κ d) : Pf Γ .bot (d+342) := by
  change Pf Γ (rename (two T κ) (telescope 2 2 witness)) 24 at h
  refine pad (unpack (d:=d+243) 2 _ witness (short.trans (by decide)) h ?_) (by omega)
  intro Δ j fields
  have t : Row Δ _ 0 := ⟨fields,by rw [depth_rename]; exact witnessDepth.trans (by decide)⟩
  rw [witness,Line.rename_and,Line.rename_and,Line.rename_comp,Line.rename_comp,
    SetArithmetic.two_map,SetArithmetic.two_map] at t
  obtain ⟨c,next⟩ := t.split
  obtain ⟨ord,rest⟩ := next.split
  have e : slots (two T κ) 2 =
      Fin.cases 0 (Fin.cases 1 (two (shiftSlots n 2 T) (shiftSlots n 2 κ))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  rw [e] at rest
  refine unpackMatrix (T:=shiftSlots n 2 T) (W:=shiftSlots n 2 W)
    (κ:=shiftSlots n 2 κ) (C:=0) (D:=1) rest.pf (carry j low) c ord ?_
  exact fun i => body (comp j i)

theorem eliminate (c : Initial.Core Γ E W R L Y κ l)
    (inc : ∀ p ∈ testsAt E, p ∈ Γ) (body : Contradiction Γ W κ d) :
    Pf Γ ((bad κ).imp .bot) (max 2100 (d+342)+50) := by
  let X := bad κ
  let H := andF (.mem 0 W.succ) (binary container 0 κ.succ)
  let Δ := H :: (X :: Γ).map (rename Fin.succ)
  let a := Force.addContext Γ X
  have h := localize (c.map a) (fun _ j => .tail _ (inc _ j)) (get List.mem_cons_self)
  have sm : depth H ≤ 600 := by
    have b := short
    simp only [H,depth_and,depth,binary,depth_rename]
    omega
  have k : Pf Δ H 0 := get List.mem_cons_self
  have j := comp a (Order.added H (X :: Γ))
  have b := capGap (sm.trans (by decide))
  have r := unpackTables (T:=0) (W:=W.succ) (κ:=κ.succ)
    (k.left b) (k.right b) (d:=d) (fun i => body (comp j i))
  have no := h.exE (q:=.bot) r (fitsGap (by
    change depth (ex H) ≤ _
    rw [depth_ex]; omega)) (of_decide_eq_true rfl)
  apply no.impI.enlarge (max_le le_rfl (capGap ?_)) le_rfl
  have z : depth X ≤ 623 := Hierarchy.FirstHead.badDepth κ
  rw [depth,depth]; omega

end Q5Bounds.Frontend.SetProof.GraphCollect.Assemble.Gap.Early.Index.DC.Exclusion
end
