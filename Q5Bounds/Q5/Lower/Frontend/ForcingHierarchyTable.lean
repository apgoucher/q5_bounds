import Q5Bounds.Q5.Lower.Frontend.ForcingHierarchyDC
import Q5Bounds.Q5.Lower.Frontend.CodeComposeCompute
import Q5Bounds.Q5.Lower.Frontend.CodeComposeStep

/-! # Bounding the pure carrier and introducing its order table -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
open Q5Bounds.Q5.Lower GraphKit
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source (Deduction)
open GraphKit.Orders (setF carrierF edgeF relationF dep_relation inLevelF dep_in)
open SetArithmetic (rename two three)
open Line.Ground (inductionF)
open Force (K Pf get pad ap)
open Q5Bounds.Frontend.SetProof.Order (extra closed)
open Order.Compose (level uniform Hit memOfIn)
open Q5Bounds.Theory (ordinalFormula)
open private Line.rename_comp Line.rename_and Line.rename_ex
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

variable {n d e : Nat} {Γ : List (HF.Formula n)} {P : HF.Formula 2} {s x y L : Fin n}

private theorem simplifyAt {p q r : HF.Formula n}
    (m : depth p ≤ 420) (t : depth q ≤ 420) (u : depth r ≤ 420)
    (h : Pf Γ (Order.Compose.iffF p (andF q r)) 2)
    (b : Pf Γ (r.imp q) d) :
    Pf Γ (Order.Compose.iffF p r) (d+108) := by
  have sm := fits (p:=andF q r) (by rw [depth_and]; omega)
  have z := fits (p:=Order.Compose.iffF p (andF q r))
    (by simp only [Order.Compose.iffF,depth_and,depth]; omega)
  have i : Pf (p :: Γ) p 0 := get List.mem_cons_self
  have j : Pf (r :: Γ) r 0 := get List.mem_cons_self
  have a := (ap (extra p (h.left z)) i).right sm
  have c := ap (extra r (h.right z)) ((ap (extra r b) j).andI j sm)
  have l := a.impI.enlarge (max_le le_rfl (fits (by rw [depth]; omega))) le_rfl
  have v := c.impI.enlarge (max_le le_rfl (fits (by rw [depth]; omega))) le_rfl
  exact pad (l.andI v (fits (by simp only [depth_and,depth]; omega))) (by omega)

/-- The bounding set is independent of the stage. -/
def boundedBySet (P : HF.Formula 2) (s L : Fin n) : HF.Formula n :=
  .all ((rename (two 0 s.succ) P).imp (.mem 0 L.succ))

def table (P : HF.Formula 2) (s : Fin n) := rename (fun _ => s) (ex (setF P))

private def spec (P : HF.Formula 2) (s B : Fin n) : HF.Formula n :=
  .all (Order.Compose.iffF (.mem 0 B.succ) (rename (two 0 s.succ) P))

private def sep (P : HF.Formula 2) (s L B : Fin n) : HF.Formula n :=
  .all (Order.Compose.iffF (.mem 0 B.succ)
    (andF (.mem 0 L.succ) (rename (two 0 s.succ) P)))

private theorem tableEq (P : HF.Formula 2) (s : Fin n) :
    table P s = ex (spec P s.succ 0) := by
  simp only [table,setF,spec,Order.Compose.iffF,Line.rename_ex,rename,
    Line.rename_and,Line.rename_comp,SetArithmetic.two_map]
  rfl

private theorem sepEq (P : HF.Formula 2) (s L : Fin n) :
    rename (Fin.cases L (fun _ : Fin 1 => s)) (PathSeparate.schema P) =
      ex (sep P s.succ L.succ 0) := by
  simp only [PathSeparate.schema,sep,Order.Compose.iffF,Line.rename_ex,rename,
    Line.rename_and,Line.rename_comp]
  have e : (Fin.cases 0 (Fin.succ ∘ Fin.cases 0
      (Fin.succ ∘ Fin.cases L (fun _ : Fin 1 => s))) : Fin 4 → Fin (n+2)) ∘
      PathSeparate.indices 1 = two 0 s.succ.succ :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  rw [e]
  rfl

private theorem exactTable {B : Fin n} (sm : depth P ≤ 420)
    (b : Pf Γ (boundedBySet P s L) d) (h : Pf Γ (sep P s L B) 0) :
    Pf Γ (spec P s B) (d+114) := by
  have t := b.fresh.enlarge
    (max_le le_rfl (fits (by simp only [depth,depth_rename]; omega))) le_rfl
  have k := h.fresh.enlarge (max_le le_rfl
    (fits (by simp only [Order.Compose.iffF,depth,depth_and,depth_rename]; omega))) le_rfl
  have a := simplifyAt (of_decide_eq_true rfl) (of_decide_eq_true rfl) ((depth_rename _ _).le.trans sm) k t
  apply a.allI.enlarge (max_le le_rfl (fits ?_)) le_rfl
  simp only [Order.Compose.iffF,depth,depth_and,depth_rename]
  omega

theorem tableOfBound (sm : depth P ≤ 420)
    (schema : closed n (PathSeparate.sepF P) ∈ Γ)
    (b : Pf Γ (boundedBySet P s L) d) :
    Pf Γ (table P s) (d+174) := by
  have r := PathSeparate.reopen P (by decide) (sm.trans (by decide)) L (fun _ => s) schema
  rw [sepEq] at r
  let q := sep P s.succ L.succ 0
  have a : Pf (q :: Γ.map (rename Fin.succ)) (boundedBySet P s.succ L.succ) d := by
    have u := b.subst Fin.succ
    rw [boundedBySet,rename,rename,Line.rename_comp,SetArithmetic.two_map] at u
    exact extra _ u
  have h := exactTable (B:=0) sm a (get List.mem_cons_self)
  have u := room (p:=ex (spec P s.succ 0))
    (by simp only [spec,Order.Compose.iffF,depth_ex,depth,depth_and,depth_rename]; omega)
  have v := room (p:=ex q)
    (by simp only [q,sep,Order.Compose.iffF,depth_ex,depth,depth_and,depth_rename]; omega)
  rw [tableEq]
  exact pad (r.exE (h.exFresh ((Nat.le_add_right _ 64).trans u)) v u) (by omega)

theorem inFirst (h : Pf Γ (relationF s x y) d) :
    Pf Γ (inLevelF x s) (max d 48 + 48) := by
  have t : Hit Γ (ex (Order.witness s x y)) d :=
    ⟨h,(dep_relation ..).trans (by decide)⟩
  have u := (Order.Compose.unpack t.opened.right.pf).left.pf
  exact t.elim (p:=inLevelF x s) (e:=48)
    (by rw [Order.Compose.renIn]; exact Order.Compose.done u)
    ((dep_in ..).trans (by decide))

def hierarchyLaw := inductionF Order.Compose.Q

theorem levelUniform (ind : closed n hierarchyLaw ∈ Γ) (o : Pf Γ (ordinalFormula s) 0) :
    Hit Γ (uniform s) (2^100+3) := by
  have h := Order.Compose.levelsOf (Γ:=Γ) ind
  have z := Order.Compose.levelAtDepth (0 : Fin (n+1))
  have m := (Hit.mk h (by rw [depth]; omega)).atSlot s
  rw [Order.Compose.renLevelAt] at m
  exact m.ap o

theorem carrierBound (ind : closed n hierarchyLaw ∈ Γ)
    (o : Pf Γ (ordinalFormula s) 0) (l : Pf Γ (level s L) 0) :
    Pf Γ (boundedBySet carrierF s L) (2^100+139) := by
  let p := rename (two 0 s.succ) carrierF
  let Δ := p :: Γ.map (rename Fin.succ)
  have u := (levelUniform ind o).push p
  rw [Order.Compose.renUniform] at u
  have a := Force.carry (Order.added p Γ) l
  rw [Order.Compose.renLevel] at a
  have h : Pf Δ p 0 := get List.mem_cons_self
  rw [show p = relationF s.succ 0 0 from Order.renameCarrier _ _] at h
  have m := memOfIn u a (inFirst h)
  apply m.impI.allI.enlarge _ (by decide)
  have q : depth p ≤ 380 := (depth_rename _ _).le.trans (dep_relation ..)
  simp only [K,price,depth]
  omega

theorem carrierExists (ind : closed n hierarchyLaw ∈ Γ)
    (schema : closed n (PathSeparate.sepF carrierF) ∈ Γ)
    (o : Pf Γ (ordinalFormula s) 0) (l : Pf Γ (level s L) 0) :
    Pf Γ (table carrierF s) (2^100+313) :=
  tableOfBound ((dep_relation ..).trans (by decide)) schema (carrierBound ind o l)

def carrierSentence : HF.Formula 0 :=
  .all (.all ((ordinalFormula 0).imp ((level 0 1).imp (table carrierF 0))))

private theorem closedTwice (p : HF.Formula 0) :
    rename (Fin.succ : Fin 1 → Fin 2) (rename Fin.succ p) = closed 2 p := by
  rw [Line.rename_comp,closed,
    show (Fin.succ : Fin 1 → Fin 2) ∘ (Fin.succ : Fin 0 → Fin 1) = Fin.elim0
      from funext fun i => i.elim0]

private theorem gen {a b : HF.Formula 0} {u v w : HF.Formula 2}
    (x : depth u ≤ 40) (y : depth v ≤ 47) (z : depth w ≤ 433)
    (body : ∀ {Δ : List (HF.Formula 2)}, closed 2 a ∈ Δ → closed 2 b ∈ Δ →
      Pf Δ u 0 → Pf Δ v 0 → Pf Δ w (2^100+313)) :
    Pf [a,b] (.all (.all (u.imp (v.imp w)))) (2^100+325) := by
  let Δ := v :: u :: ([a,b].map (rename Fin.succ)).map (rename Fin.succ)
  have i : closed 2 a ∈ Δ := by
    rw [← closedTwice]
    exact .tail _ (.tail _ (.head _))
  have j : closed 2 b ∈ Δ := by
    rw [← closedTwice]
    exact .tail _ (.tail _ (.tail _ (.head _)))
  have h := body i j (get (.tail _ (.head _))) (get (.head _))
  apply h.impI.impI.allI.allI.enlarge _ le_rfl
  simp only [price,K,depth]
  omega

private theorem introduceTable :
    Pf [hierarchyLaw,PathSeparate.sepF carrierF] carrierSentence (2^100+325) := by
  have s : depth (table carrierF (0 : Fin 2)) ≤ 433 := by
    rw [table,depth_rename,depth_ex]
    exact Nat.add_le_add_right (Orders.dep_set _ ((dep_relation ..).trans (by decide))) _
  exact gen (Order.Compose.ordDepth (0 : Fin 2)) (Order.Compose.levelDepth 0 1) s
    (fun i j a b => carrierExists i j a b)

open Source.Forcing.Realize.Critical (context)
open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open CutoffCompactness ScopeCalculus MoveLive

theorem carrierGround :
    Deduction context (ambient carrierSentence Fin.elim0) K (2^253 + 4636 + (2^100+325)) := by
  have supply : Supply context Fin.elim0 [hierarchyLaw,PathSeparate.sepF carrierF] K
      (2^253 + 4636) := by
    refine ⟨fun i => i.elim0,?_⟩
    intro p hp
    rw [Line.read_ambient]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact (inductionGround Order.Compose.Q
        (Order.Compose.Qdepth.trans (by decide))).enlarge (by decide) le_rfl
    · obtain rfl := List.mem_singleton.mp hp
      exact (PathSeparate.sepGround carrierF (by decide)
        ((dep_relation ..).trans (by decide))).enlarge (by decide) (by decide)
  have h := introduceTable.transport le_rfl supply
  rw [Line.read_ambient] at h
  exact h

end Q5Bounds.Frontend.SetProof.Hierarchy.FirstHead
end
