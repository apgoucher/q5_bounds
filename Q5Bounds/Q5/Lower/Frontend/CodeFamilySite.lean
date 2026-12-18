import Q5Bounds.Q5.Lower.Frontend.CodeFamilySiteGraph

/-! # Producing the live family in the original atomic context

The site contributes one height, then eight graph parameters. Only
the number set and the top level still need to be opened in that graph.
All eleven witnesses are discharged before the family is returned.
-/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Decide.FamilySite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open SetArithmetic (rename two)
open GraphKit (depth depth_ex depth_and depth_rename)
open GraphKit.Orders (regularF carrierF)
open Force (Pf K Site get ap pad carry comp progressSite)
open Q5Bounds.Frontend.SetProof.Order.Compose
open private Line.rename_comp Line.rename_ex Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
    {w : Site n} {f : Fin n → Fin m} {κ L W t M : Fin n} {q : HF.Formula n}

open Prepared (telescope telescopeDepth shiftSlots openBlock)
open private NameChild.stage NameChild.stageDepth NameChild.shape
  from Q5Bounds.Q5.Lower.Frontend.CodeNameChildSite
open private Order.split from Q5Bounds.Q5.Lower.Frontend.CodeSetOrderSite

private def slots (n : Nat) (i : Fin 8) : Fin (n+8) :=
  ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.le_add_left _ _)⟩

private theorem heightShape (t : Fin n) :
    Order.atHeight t = telescope n 8 (link (slots n) (shiftSlots n 8 t)) := by
  simp only [Order.atHeight,Link.lastHeight,telescope,Line.rename_ex,Line.rename_and,
    Line.rename_comp,link]
  iterate 8 apply congrArg ex
  refine congrArg₂ andF rfl ?_
  apply congrArg (fun g => rename g graph)
  funext i
  repeat' first | rfl | exact Fin.elim0 i | refine Fin.cases ?_ ?_ i <;> clear i <;> try intro i

private theorem Head.run (h : Head Γ w t) (sm : price q + 64 ≤ K)
    (body : Use Γ w q d) : Pf Γ q (8192+d+483) := by
  let s := shiftSlots n 8
  let p := link (slots n) (s t)
  have b : depth (Order.atHeight t) ≤ 710 := by
    rw [Order.atHeight,depth_rename]
    exact Order.lastDepth
  have a := h.height
  rw [heightShape] at a b
  have cap : price (telescope n 8 p) + 64 ≤ K := by
    unfold p s price K
    omega
  rw [telescopeDepth] at b
  have low : depth p ≤ 710 := by unfold p s; omega
  have i : Force.extend s Γ (p :: Γ.map (rename s)) :=
    fun _ u => .tail _ (List.mem_map_of_mem u)
  have sm' : price (rename s q) + 64 ≤ K := by rw [price,depth_rename]; exact sm
  have e := (h.map i).fromGraph (a:=slots n) (get List.mem_cons_self) low sm' (body.map i)
  exact pad (openBlock (m:=8) (u:=p) (v:=q) a e cap sm) (by omega)

/-- Eliminate the entire order and graph scope for a goal in the original slots. -/
theorem withData (k : Ground Γ) (h : Pf Γ (Prepared.siteAt w) 0)
    (sm : price q + 64 ≤ K) (body : Use Γ w q d) : Pf Γ q (8192+d+531) := by
  rw [NameChild.shape] at h
  have r := NameChild.stageDepth w
  have cap : price (ex (NameChild.stage w)) + 64 ≤ K := by
    unfold price K
    omega
  rw [depth_ex] at r
  let A := NameChild.stage w
  have i := Atoms.Mem.bind (Γ:=Γ) (a:=A)
  have a : Pf (A :: Γ.map (rename Fin.succ)) A 0 := get List.mem_cons_self
  obtain ⟨last,u,c⟩ := Order.split a ((Nat.le_add_right _ 3).trans r)
  obtain ⟨_,u,c⟩ := Order.split u c
  obtain ⟨car,u,c⟩ := Order.split u c
  obtain ⟨_,names,_⟩ := Order.split u c
  have head : Head (A :: Γ.map (rename Fin.succ)) (w.map Fin.succ) 0 :=
    ⟨k.map i,last,car,names⟩
  have sm' : price (rename Fin.succ q) + 64 ≤ K := by rw [price,depth_rename]; exact sm
  exact pad (h.exE (q:=q) (head.run sm' (body.map i)) cap sm) (by omega)

/-- The bound leaves room below 2^244 for the two numerical laws. -/
theorem build {Ω : List (HF.Formula 1)} (h : Inputs Ω)
    (body : ∀ {m : Nat} {Δ : List (HF.Formula m)} {f : Fin 16 → Fin m},
      Force.extend f (Atoms.context Ω) Δ → ∀ W κ L t M,
      Data Δ (Atoms.site.map f) W κ L t M → Pf Δ (rename f family) (2^244-65536)) :
    Pf (Atoms.context Ω) family (2^244) := by
  have k : Ground (Order.base 11 Ω) :=
    ⟨h.equality.atBase 11,source h.meet,levelsOf (source h.levels)⟩
  have i : Force.extend Atoms.old (atSite Ω) (Atoms.context Ω) :=
    fun _ a => List.mem_map_of_mem a
  have original : Pf (atSite Ω) (Prepared.siteAt progressSite) 0 := get List.mem_cons_self
  have site := carry i original
  rw [Prepared.siteAt,Line.rename_comp,SetArithmetic.three_map] at site
  have sm : price family + 64 ≤ K := by
    have r := familyDepth
    unfold price K
    omega
  exact pad (withData (w:=Atoms.site) (d:=2^244-65536) ((k.push Prepare.site).map i)
    site sm body) (by decide)

end Q5Bounds.Frontend.SetProof.Decide.FamilySite
end
