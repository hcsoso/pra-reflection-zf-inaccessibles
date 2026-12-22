import TimeTravelZF.CertificateSessionMinimumSeedDenotationSum
import TimeTravelZF.CertificateClosureUnary
import TimeTravelZF.CertificateQuoteLiteralCorrect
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

def args (d u v a b : Term n) : Fin 5 → Term n :=
  Fin.cases d (Fin.cases u (Fin.cases v (Fin.cases a (Fin.cases b Fin.elim0))))

def linked (d u v a b : Term n) :=
  Pattern.form (direct (args d u v a b)) (link (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

def goal (d u v x : Term n) :=
  linked (target d) u v (Walk.raised 1 (arithmetic x d)) (quotedTerm x)

structure Scope (Δ : List (Formula n)) (w g m u v : Term n) where
  ctx : Proof Δ (envOk w g)
  hu : Proof Δ (expression w u)
  hv : Proof Δ (expression w v)
  le : Proof Δ (lower w (.unary .succ (.unary .succ m)))
  read : ∀ j, Proof Δ (lower m (.unary .succ j)) →
    Row Δ w g (equals (ClaimCode.Matching.lookup j v) (cons .zero (.unary .succ (.unary .succ j))))

def linkedOk (hd : Proof Δ (expression w d)) (hu : Proof Δ (expression w u))
    (hv : Proof Δ (expression w v)) (ha : Proof Δ (expression w a))
    (hb : Proof Δ (expression w b)) : Proof Δ (well w (linked d u v a b)) := by
  have ok : ∀ i, Proof Δ (expression w (args d u v a b i)) :=
    Fin.cases hd (Fin.cases hu (Fin.cases hv (Fin.cases ha (Fin.cases hb (fun k => Fin.elim0 k)))))
  exact Pattern.formProof (directValid ok).valid (link (.var 0) (.var 1) (.var 2) (.var 3) (.var 4))

def binMove (j : Nat) (l : Proof Δ (.eq a b)) (r : Proof Δ (.eq x y)) :
    Proof Δ (.eq (Translation.bin j a x) (Translation.bin j b y)) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
    (mapTwo .nodeCode l (mapTwo .nodeCode r (.refl _)))))

def move (d u v : Term n) (e : Proof Δ (.eq a x)) (f : Proof Δ (.eq b y)) :
    Proof Δ (.eq (linked d u v a b) (linked d u v x y)) :=
  pairMove 1 (binMove (program Partial.closeCode) e (.refl _)) (binMove (program Partial.closeCode) f (.refl _))
end TermLink

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
