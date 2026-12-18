import TimeTravelZF.BoundaryTableElim
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid Travel.Agreement
open Inputs Inputs.Archive Inputs.Archive.Links Inputs.Archive.Links.Cert
open Cert.Vault.Special
open Vault.Correspondence (agreement)
open Exit Reindex Lowering Placement Funding Annotation
open Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth (recordAt sourceTable)
variable {n : Nat} {Δ : List (Formula n)}
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
variable {log table ctx xs ann refs ms tag : Term n}

open Track.Batch (baseAt)
open ProofTree (inactive rebuild)
open ProofTree.Parametric (valid relabel make)

def positive {i : Nat} (ne : i ≠ 8) :
    Proof Δ (Inputs.row testAt (baseAt N p s log y (Env.obj y)) (tagTerm i f) x z) :=
  give (inactive ne)

def combine (z : Term n) (left : Proof Δ (valid testAt N p s log y f x a))
    (right : Proof Δ (valid testAt N p s log y g w b)) :
    let F := joinCode 9 f g
    let X := evidencePair x w
    Proof Δ (valid testAt N p s log y F X (node (header F X y z) a b)) := by
  have L := relabel (.refl _) (ProofTree.leftField 9 f g).symmEq (ProofTree.leftField 2 x w).symmEq left
  have R := relabel (.refl _) (ProofTree.rightField 9 f g).symmEq (ProofTree.rightField 2 x w).symmEq right
  exact make (.conjIntro (positive (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (rebuild 2 x w) (.conjIntro L R))))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def packObject (z b : Term n) (self : Proof Δ (agrees s t t))
    (body : Proof Δ (valid testAt N p s log (Env.extended false y t) f x a)) :
    let F := tagTerm 10 f
    let X := tagTerm 3 (pair t x)
    Proof Δ (valid testAt N p s log y F X (node (header F X y z) a b)) := by
  have e := (ProofTree.leftField (Δ := Δ) 3 t x).symmEq
  have H := relabel (mapTwo (extendFrame false) (.refl y) e) (tailEq (.numeral 10) f).symmEq
    (ProofTree.rightField 3 t x).symmEq body
  exact make (.conjIntro (positive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (rebuild 3 t x)
      (.conjIntro (Occurrence.transport e e self) H)))) (inactive (by decide)))))

def packNumber (z b : Term n)
    (body : Proof Δ (valid testAt N p s log (Env.extended true y t) f x a)) :
    let F := tagTerm 11 f
    let X := tagTerm 4 (pair t x)
    Proof Δ (valid testAt N p s log y F X (node (header F X y z) a b)) := by
  have e := (ProofTree.leftField (Δ := Δ) 4 t x).symmEq
  have H := relabel (mapTwo (extendFrame true) (.refl y) e) (tailEq (.numeral 11) f).symmEq
    (ProofTree.rightField 4 t x).symmEq body
  exact make (.conjIntro (positive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ (.conjIntro (rebuild 4 t x) H))))))

end TimeTravelZF.Inaccessible.Deduction.Permanent.ByTable
