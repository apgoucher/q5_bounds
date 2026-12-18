import Q5Bounds.Q5.Lower.Frontend.CodeRowMPZero

/-! # Local arithmetic rules for the joint induction in the MP row -/
noncomputable section
namespace Q5Bounds.Frontend.SetProof.Row.MP.Ring
open Q5Bounds.Q5.Lower
open LaverWA0 VonNeumannArithmetic
open CodeInduction
open Source.Forcing.Arithmetic (prodF)
open SetArithmetic (rename two three)
open GraphKit (depth depth_and depth_rename)
open DecoderArithmetic
open DecoderLookup (mpDist mpAssoc)
open private Line.rename_plus Line.rename_prod Line.rename_comp Line.rename_and
  from Q5Bounds.Q5.Lower.Frontend.CodeLineTheory
open private Unpair.plusDepth Unpair.prodDepth
  from Q5Bounds.Q5.Lower.Frontend.CodeDecoderUnpairIntro
open Commutative (Facts)
open AddSeed (Pf Env ap get pad extra)
open Values (carry closedMap num succMap)
open Unpair (plusMap prodMap)
variable {n m d : Nat} {Γ : List (HF.Formula n)} {Δ : List (HF.Formula m)}
  {f : Fin n → Fin m} {x y z u v i j p q w a b c : Fin n}

open private Unpair.Interchange.changeEnds
  from Q5Bounds.Q5.Lower.Frontend.CodeRowExchangePoint

theorem distApply (l : Pf Γ (rename (fun _ => i) mpDist) 24)
    (s : Pf Γ (plus x y u) d) (t : Pf Γ (prodF x i p) d)
    (r : Pf Γ (prodF y i q) d) (h : Pf Γ (prodF u i w) d) :
    Pf Γ (plus p q w) (max 36 d + 4) := by
  let σ : Fin 7 → Fin n := Fin.cases w (Fin.cases q (Fin.cases p (Fin.cases u (three y x i))))
  have g := Deriv.specialiseBlock (n:=1) (m:=6) (ρ:=fun _ => i)
    (p:=.imp (plus 5 4 3) (.imp (prodF 5 6 2)
      (.imp (prodF 4 6 1) (.imp (prodF 3 6 0) (plus 2 1 0))))) l σ
    (Fin.cases rfl fun k => k.elim0) (by decide +kernel)
  simp only [rename,Line.rename_plus,Line.rename_prod] at g
  exact pad (ap (ap (ap (ap g s) t) r) h) (by omega)

theorem assocApply (l : Pf Γ (rename (fun _ => i) mpAssoc) 24)
    (v : Pf Γ (rename (fun _ => x) mpDist) 0) (t : Pf Γ (prodF x y u) 0)
    (r : Pf Γ (prodF y i p) 24) (h : Pf Γ (prodF u i w) 24) :
    Pf Γ (prodF x p w) 38 := by
  let body : HF.Formula 6 := .imp (prodF 4 3 2) (.imp (prodF 3 5 1)
    (.imp (prodF 2 5 0) (prodF 4 1 0)))
  have g := Deriv.specialiseBlock (n:=1) (m:=1) (ρ:=fun _ => i)
    (p:=.imp (rename (fun _ => 0) mpDist) (universals 2 4 body)) l (two x i)
    (Fin.cases rfl fun k => k.elim0) (by decide +kernel)
  rw [rename,Line.rename_comp] at g
  let σ : Fin 6 → Fin n := Fin.cases w (Fin.cases p (Fin.cases u (three y x i)))
  have z := Deriv.specialiseBlock (n:=2) (m:=4) (ρ:=two x i) (p:=body)
    (ap g v) σ (Fin.cases rfl (Fin.cases rfl fun k => k.elim0)) (by decide +kernel)
  simp only [body,rename,Line.rename_prod] at z
  exact ap (ap (ap z t) r) h

theorem previous (F : Facts Γ) (s : Pf Γ (successor i j) 24)
    (t : Pf Γ (prodF x i a) 24) (h : Pf Γ (prodF x j p) 0) :
    Pf Γ (plus a x p) 26048 := by
  have v := F.data.sum (Commutative.mulNumber t) (input h)
  refine Values.pick (p:=plus a x p) (e:=26000) Values.addSize v
    (by rw [Unpair.plusDepth]; decide) ?_
  intro m Δ f k z _ g
  rw [Line.rename_plus]
  have g' : Pf Δ (plus (f a) (f x) z) 24 := g
  have B := F.map k
  have j' := Unpair.LeftProof.move B.data (pad (prodMap k t) (by decide)) (succMap k s) g'
  let r := prodF (f x) (f j) z
  have C := B.map (Force.addContext Δ r)
  have e := Unpair.LeftProof.sameMul (x:=f x) (y:=f j) (u:=z) C.data C.compare
    (get List.mem_cons_self) (extra r (pad (prodMap k h) (by decide)))
  exact Unpair.LeftProof.moveOutput B.data.basis.env
    (pad (e.inlineProof j') (by decide)) (pad g' (by decide))

theorem exchange (F : Facts Γ) (H : Unpair.Interchange.Ind Γ)
    (r : Pf Γ (plus a b x) 48) (s : Pf Γ (plus a c y) 48) (t : Pf Γ (plus x c z) 48) :
    Pf Γ (plus y b z) 27119 := by
  have h := Unpair.Interchange.induct F.data F.compare F.addInd H a (Difference.guards s).2
  refine Unpair.Interchange.takeSums (p:=plus y b z) (e:=24000)
    (Unpair.Interchange.atValue h r) (by rw [Unpair.plusDepth]; decide) ?_
  intro m Δ f k u v l g w
  rw [Line.rename_plus]
  have B := F.map k
  have e := Unpair.LeftProof.sameAdd B.data B.compare (pad l (by decide)) (plusMap k s)
  have q := Unpair.LeftProof.sameAdd B.data B.compare (pad w (by decide)) (plusMap k t)
  exact Unpair.Interchange.changeEnds B.data.basis.env e q (pad g (by decide))

theorem commute (F : Facts Γ) (a : Pf Γ (plus x y z) 48) :
    Pf Γ (plus y x z) (2^219) :=
  Commutative.addSmall F.data F.compare F.left F.addInd F.ind (Difference.guards a).1
    (Difference.guards a).2 a

end Q5Bounds.Frontend.SetProof.Row.MP.Ring
end

