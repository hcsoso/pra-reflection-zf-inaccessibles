import TimeTravelZF.BoundaryTITowerDispatch
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
variable {k : Nat} {tab board bound labels : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
namespace Tower
variable {G : Site n} {T : Signed.Formula}
open Deduction.Permanent
open Track.Batch (noteAt refAt images)

def destination (G : Site n) (w f x c : Term n) :=
  let z := Cert.pointer c
  Formula.conj (Nested.recovered G.level G.budget G.table G.pages G.board G.log G.bound w f x z)
    (Internal.lower (snd (fst (snd (snd z))))
      (.unary .succ (Funding.required (sourceF (refAt (fst z))))))

def changeTarget (call : Proof Δ (target G u f x c))
    (same : Proof Δ (compatible (quoted σ A) (tl f)))
    (link : Proof Δ (agreement w u (quoted σ A) (tl f))) :
    Proof Δ (destination G w (quoted σ A) x c) := by
  have recov := Proof.conjLeft call
  have old := Proof.conjLeft recov
  have shape := Links.join (Proof.conjLeft (Proof.conjRight old)) (Signature.reverse same)
  have code := Proof.conjLeft (Proof.conjRight (Proof.conjRight old))
  exact .conjIntro (.conjIntro (.conjIntro (.conjLeft old)
    (.conjIntro shape (.conjIntro (code.eqTrans link.symmEq) (objectFree shape))))
      (.conjRight recov)) (.conjRight call)

def prepared (G : Site n) (labels w f x c : Term n) (r : Output n) :=
  Formula.conj (destination G w f x c)
    (certified G.level G.budget G.table G.pages G.board (snapshot G.level G.pages G.board)
      G.log G.bound labels w f r)

def send (dir : Directory n) (labels : Term n) (h : Matches Δ w σ xs A.arity)
    (ok : Proof Δ (Witness.supports xs z A))
    (rows : Proof Δ (files G.level G.budget G.table G.pages G.board (snapshot G.level G.pages G.board)
      G.log G.bound dir w σ z i A))
    (call : Proof Δ (target G u f x c))
    (shape : Proof Δ (compatible (quoted σ A) (tl f)))
    (link : Proof Δ (agreement w u (quoted σ A) (tl f))) :
    Proof Δ (prepared G labels w (quoted σ A) x c (emit dir w σ z i A)) :=
  .conjIntro (changeTarget call shape link) (towerProof dir labels h ok rows)

def noFiles {w z : Term n} {σ : Nat → Num} {i : Nat} (dir : Directory n) (A : Signed.Formula)
    (free : direct A = true) :
    Proof Δ (files k N tab p board s log bound dir w σ z i A) := by
  match A with
  | .atom _ => exact .refl _
  | .neg _ => cases free
  | .conj A B =>
    have h := Bool.and_eq_true _ _ |>.mp free
    exact .conjIntro (noFiles dir A h.1) (noFiles dir B h.2)
  | .ex B => exact noFiles dir B free
termination_by structural A

def sendDirect (t : Checked Δ G u f x c w σ (.neg A))
    (h : Matches Δ w σ xs A.arity) (free : direct A = true)
    (ok : Proof Δ (Witness.supports xs z A)) :
    Proof Δ (prepared G labels w (quoted σ A) x c
      (emit (fun _ => (.zero,.zero)) w σ z i A)) := by
  have r := t.callback
  exact send _ labels h ok (noFiles _ A free) (.conjLeft r)
    (.conjLeft (.conjRight r)) (.conjRight (.conjRight r))

end Tower

end TimeTravelZF.Inaccessible.Induction.NumericBridge
