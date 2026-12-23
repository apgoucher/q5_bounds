import Q5Bounds.Q5.Lower.Frontend.ForcingRetainedPairs

/-! # Carrier, order and DC facts in any extension of the five-pair context -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction CodeInduction.ForcedFinish
open Source.Forcing Source.Forcing.Realize
open Q5Bounds.Choice.SetForcing
open SetArithmetic (rename two three)
open GraphKit
open Force
open private Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory

open private bounds from Q5Bounds.Q5.Lower.Frontend.ForcingHeadSiteDC
open private Paid Paid.mk Paid.pf Paid.split from Q5Bounds.Q5.Lower.Frontend.CodePrepared
open private Prepared.Part Prepared.both Prepared.one from Q5Bounds.Q5.Lower.Frontend.CodePreparedPack
open Pin (P)
namespace Five
variable {n m : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {Ω : List (HF.Formula 1)} {f : Fin 19 → Fin n}

structure Table (Γ : List (HF.Formula n)) (p r x : Fin n) : Prop where
  carrier : Pf Γ (Pin.carrier p x) 48
  order : Pf Γ (Pin.relation r x) 48
  dc : Pf Γ (rename (three p r x) dcOrder) 48

private theorem table (x : Fin m) {g : Fin (m+2) → Fin n}
    (i : Force.extend g (add Δ x) Γ) :
    Table Γ (g 0) (g 1) (g x.succ.succ) := by
  have h : Pf Γ (rename g (rename (three 0 1 x.succ.succ) orderBody)) 0 :=
    get (i _ List.mem_cons_self)
  rw [Line.rename_comp,SetArithmetic.three_map] at h
  have sm := (depth_rename (three (g 0) (g 1) (g x.succ.succ)) orderBody).le.trans bounds.1
  simp only [orderBody,Line.rename_and,Line.rename_comp,SetArithmetic.two_map] at sm h
  have k := Paid.mk h
    ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 sm) 24).trans (by decide))
  obtain ⟨a,t⟩ := Paid.split k
  obtain ⟨b,c⟩ := Paid.split t
  exact ⟨pad (Paid.pf a) (by decide),Paid.pf b,Paid.pf c⟩

structure All (Γ : List (HF.Formula n)) (f : Fin 19 → Fin n) : Prop where
  u : Table Γ (f 8) (f 9) (f 12)
  middle : Table Γ (f 6) (f 7) (f 13)
  a : Table Γ (f 4) (f 5) (f 14)
  v : Table Γ (f 2) (f 3) (f 15)
  b : Table Γ (f 0) (f 1) (f 16)

theorem tables (i : Force.extend f (context Ω) Γ) : All Γ f := by
  have j := Force.comp (into (atV Ω) 14) i
  have k := Force.comp (into (atA Ω) 11) j
  have l := Force.comp (into (atLambda Ω) 8) k
  have m := Force.comp (into (atU Ω) 5) l
  exact ⟨table (Δ:=retained Ω) 2 m, table (Δ:=atU Ω) 5 l, table (Δ:=atLambda Ω) 8 k,
    table (Δ:=atA Ω) 11 j, table (Δ:=atV Ω) 14 i⟩

/-- The two mixed conditions d and q, name domain N and checked name z
complete the nineteen slots. The ten table variables come from the graph. -/
def slots (f : Fin 19 → Fin n) (d q N z : Fin n) (i : Fin 19) : Fin n :=
  match i.val with
  | 0 => f 8
  | 1 => f 2
  | 2 => f 3
  | 3 => f 4
  | 4 => d
  | 5 => f 10
  | 6 => f 11
  | 7 => f 12
  | 8 => f 13
  | 9 => f 14
  | 10 => f 15
  | 11 => f 16
  | 12 => f 17
  | 13 => q
  | 14 => f 0
  | 15 => f 1
  | 16 => N
  | 17 => z
  | _ => f 18

variable {d q N z : Fin n}
theorem graphSlots (f : Fin 19 → Fin n) (d q N z : Fin n) :
    Pin.graphFields (slots f d q N z) = f ∘ shiftSlots 9 10 ∘ Fin.castSucc := by
  funext i
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun x => x.elim0)))))))) i

theorem All.pins (h : All Γ f) : Pin.Tables Γ (slots f d q N z) :=
  ⟨pad h.u.carrier (by decide),pad h.v.carrier (by decide),pad h.v.order (by decide),
   pad h.a.carrier (by decide)⟩

theorem All.lastSets (h : All Γ f)
    (names : Pf Γ (rename (two N (f 16)) NameTests.nameSet) (P-48)) :
    Pf Γ (rename (Pin.fields (slots f d q N z)) terminal) P := by
  have a : Prepared.Part Γ (rename (Pin.fields (slots f d q N z)) terminal) (P-48) 48 := by
    simp only [terminal,Line.rename_and,Line.rename_comp,SetArithmetic.two_map]
    exact Prepared.both (Prepared.one (pad h.b.carrier (by decide)))
      (Prepared.both (Prepared.one (pad h.b.order (by decide))) (Prepared.one names))
  exact pad (a (by rw [price,depth_rename]; exact
    (Nat.add_le_add_left (Nat.mul_le_mul_left 4 terminalDepth) 24).trans (by decide))) (by decide)

end Five

end Q5Bounds.Frontend.SetProof.Prepared.Bearing.HeadSite
end
