import TimeTravelZF.CertificateInstanceScan

set_option autoImplicit false
set_option maxHeartbeats 30000
namespace TimeTravelZF.Arithmetic.Certificate.InstanceCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)

open Aux
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Substitution (raised raisedSucc)
variable {m d k : Nat} {xs : List (Term n)}

theorem formulaEq (s : Slots k xs) (B : F) (h : B.num ≤ xs.length + d) :
    raised k (FCode (formulaCode B) d) = term (Specialize.formula xs d B) := by
  induction B generalizing d with
  | eq a b =>
    simp only [formulaCode,nodeEq,↓reduceIte,tag,unpair_pair,pair,fixedNum]
    rw [Target.numeralEq a n,
      Target.numeralEq b n]
    exact joinEq 0 _ _
  | mem a b =>
    simp only [formulaCode,nodeEq,↓reduceIte,show (1:Nat) ≠ 0 by decide,tag,unpair_pair,pair,fixedNum]
    rw [Target.numeralEq a n,Target.numeralEq b n]
    exact joinEq 1 _ _
  | prec a b =>
    simp only [formulaCode,nodeEq,↓reduceIte,show (2:Nat) ≠ 0 by decide,show (2:Nat) ≠ 1 by decide,
      tag,unpair_pair,pair,fixedNum]
    rw [Target.numeralEq a n,Target.numeralEq b n]
    exact joinEq 2 _ _
  | roof a =>
    simp only [formulaCode,nodeEq,↓reduceIte,show (3:Nat) ≠ 0 by decide,show (3:Nat) ≠ 1 by decide,
      show (3:Nat) ≠ 2 by decide,tag,fixedNum]
    rw [Target.numeralEq a n]
    exact DenialCode.tagEq 3 _
  | bank a =>
    simp only [formulaCode,nodeEq,↓reduceIte,show (4:Nat) ≠ 0 by decide,show (4:Nat) ≠ 1 by decide,
      show (4:Nat) ≠ 2 by decide,show (4:Nat) ≠ 3 by decide,tag,fixedNum]
    rw [Target.numeralEq a n]
    exact DenialCode.tagEq 4 _
  | row t a =>
    simp only [formulaCode,nodeEq,↓reduceIte,show (5:Nat) ≠ 0 by decide,show (5:Nat) ≠ 1 by decide,
      show (5:Nat) ≠ 2 by decide,show (5:Nat) ≠ 3 by decide,show (5:Nat) ≠ 4 by decide,
      tag,unpair_pair,pair,fixedNum]
    rw [Target.numeralEq a n,termEq s t h]
    exact joinEq 5 _ _
  | numEq a b =>
    rw [F.num] at h
    simp only [formulaCode,nodeEq,↓reduceIte,show (6:Nat) ≠ 0 by decide,show (6:Nat) ≠ 1 by decide,
      show (6:Nat) ≠ 2 by decide,show (6:Nat) ≠ 3 by decide,show (6:Nat) ≠ 4 by decide,
      show (6:Nat) ≠ 5 by decide,tag,unpair_pair,pair,termEq s a (Nat.le_trans (Nat.le_max_left _ _) h),
      termEq s b (Nat.le_trans (Nat.le_max_right _ _) h)]
    exact joinEq 6 _ _
  | lt a b =>
    rw [F.num] at h
    simp only [formulaCode,nodeEq,↓reduceIte,show (7:Nat) ≠ 0 by decide,show (7:Nat) ≠ 1 by decide,
      show (7:Nat) ≠ 2 by decide,show (7:Nat) ≠ 3 by decide,show (7:Nat) ≠ 4 by decide,
      show (7:Nat) ≠ 5 by decide,show (7:Nat) ≠ 6 by decide,tag,unpair_pair,pair,termEq s a (Nat.le_trans (Nat.le_max_left _ _) h),
      termEq s b (Nat.le_trans (Nat.le_max_right _ _) h)]
    exact joinEq 7 _ _
  | neg b ih =>
    simp only [formulaCode,nodeEq,↓reduceIte,show (8:Nat) ≠ 0 by decide,show (8:Nat) ≠ 1 by decide,
      show (8:Nat) ≠ 2 by decide,show (8:Nat) ≠ 3 by decide,show (8:Nat) ≠ 4 by decide,
      show (8:Nat) ≠ 5 by decide,show (8:Nat) ≠ 6 by decide,show (8:Nat) ≠ 7 by decide,
      tag,ih h]
    exact DenialCode.tagEq 8 _
  | conj a b l r =>
    rw [F.num] at h
    simp only [formulaCode,nodeEq,↓reduceIte,show (9:Nat) ≠ 0 by decide,show (9:Nat) ≠ 1 by decide,
      show (9:Nat) ≠ 2 by decide,show (9:Nat) ≠ 3 by decide,show (9:Nat) ≠ 4 by decide,
      show (9:Nat) ≠ 5 by decide,show (9:Nat) ≠ 6 by decide,show (9:Nat) ≠ 7 by decide,
      show (9:Nat) ≠ 8 by decide,tag,unpair_pair,pair,l (Nat.le_trans (Nat.le_max_left _ _) h),
      r (Nat.le_trans (Nat.le_max_right _ _) h)]
    exact joinEq 9 _ _
  | ex b ih =>
    simp only [formulaCode,nodeEq,↓reduceIte,show (10:Nat) ≠ 0 by decide,show (10:Nat) ≠ 1 by decide,
      show (10:Nat) ≠ 2 by decide,show (10:Nat) ≠ 3 by decide,show (10:Nat) ≠ 4 by decide,
      show (10:Nat) ≠ 5 by decide,show (10:Nat) ≠ 6 by decide,show (10:Nat) ≠ 7 by decide,
      show (10:Nat) ≠ 8 by decide,show (10:Nat) ≠ 9 by decide,tag,ih h]
    exact DenialCode.tagEq 10 _
  | exN b ih =>
    rw [F.num] at h
    simp only [formulaCode,nodeEq,↓reduceIte,show (11:Nat) ≠ 0 by decide,show (11:Nat) ≠ 1 by decide,
      show (11:Nat) ≠ 2 by decide,show (11:Nat) ≠ 3 by decide,show (11:Nat) ≠ 4 by decide,
      show (11:Nat) ≠ 5 by decide,show (11:Nat) ≠ 6 by decide,show (11:Nat) ≠ 7 by decide,
      show (11:Nat) ≠ 8 by decide,show (11:Nat) ≠ 9 by decide,show (11:Nat) ≠ 10 by decide,
      tag,ih (d := d+1) (by omega)]
    exact DenialCode.tagEq 11 _

end TimeTravelZF.Arithmetic.Certificate.InstanceCode