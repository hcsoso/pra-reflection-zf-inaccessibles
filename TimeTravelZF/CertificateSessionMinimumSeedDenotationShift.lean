import TimeTravelZF.CertificateSessionMinimumSeedDenotationCases
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open DenialCode (termP atomP formP)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b d m i : Term n}
set_option maxHeartbeats 1000000

open TreeScan.Library
open TreeScan.Library.Partial (protectSlot zeroSlot)
open TreeScan.Travel (fst snd)
open Inaccessible.Induction.Transfer
open Script.Scan TreeScan Lowering
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Special.Mixed (selectLive selectZero)
namespace TermLink
variable {u t p q r : Term n}

open Inaccessible.Induction
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked (quotedTerm normalized)
open SourceProgram.Checked.AllowanceRead (target)
variable {g : Term n}

def standardTag (j : Nat) (x : Term n) := Translation.bin (program .nodeCode)
  (Pattern.expr (fun i => cons .zero (.numeral i.val)) (Term.numeral (n := 0) j)) x

def shifted (x : Term n) :
    Proof Δ (.eq (Walk.Action.term .shift .zero x) (Walk.raised 1 x)) :=
  (shiftAt (.refl x)).symmEq

def raiseTag (j : Nat) (x : Term n) :
    Proof Δ (.eq (Walk.raised 1 (tag j x)) (standardTag j (Walk.raised 1 x))) := by
  have h := Template.Root.congr (Δ := Δ) .shift .zero (numeralEq j)
  exact (shifted _).symmEq.eqTrans (ClaimCode.Path.ArithmeticRead.binAction .shift _
    (h.eqTrans (Template.Standard.copyExpr _ _ _ _ (fun k => Fin.elim0 k) _)) (shifted x))

def raisePair (x y : Term n) :
    Proof Δ (.eq (Walk.raised 1 (SeedDenotation.pair x y)) (SeedDenotation.pair (Walk.raised 1 x) (Walk.raised 1 y))) :=
  (shifted _).symmEq.eqTrans (ClaimCode.Path.ArithmeticRead.binAction .shift _ (shifted x) (shifted y))

def raiseMove (h : Proof Δ (.eq x y)) :
    Proof Δ (.eq (Walk.raised 1 x) (Walk.raised 1 y)) :=
  (shiftAt h).eqTrans (shifted _)

def raiseOk (h : Proof Δ (expression w x)) : Proof Δ (expression (.unary .succ w) (Walk.raised 1 x)) :=
  (directValid (xs := fun _ : Fin 1 => x) (fun _ => h)).valid 1 0

def standardMove (j : Nat) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (standardTag j x) (standardTag j y)) := binMove _ (.refl _) e

def standardOk (j : Nat) (e : Proof Δ (expression w x)) :
    Proof Δ (expression w (standardTag j x)) :=
  appTwo .nodeCode (Pattern.exprProof _ (fun i => Fin.elim0 i) _) e

end TermLink

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
