include "model3.dfy"

module Lemmas3 {
    import opened Model3

    // lemma workerActiveThenNumActivePositive(s: State, idx: nat)
    // requires 0 <= idx <= |s.workers|
    // ensures s.workers[idx] == 1 ==> getNumActive(s.workers) > 0
    // ensures s.numActive == getNumActive(s.workers)
    // {
        
    // }

    lemma EventTypeEqualityIsTransitive(arr: array<Event>)
    requires 0 < arr.Length
    requires forall i :: 0 <= i < arr.Length - 1 ==> arr[i].evType == arr[i + 1].evType
    ensures forall i, j :: 0 <= i <= arr.Length - 1 && 0 <= j <= arr.Length - 1 ==> arr[i].evType == arr[j].evType
    {
        var i := 0;
        while i <= arr.Length - 1
        invariant 0 <= i <= arr.Length
        invariant i < arr.Length ==> arr[i].evType == arr[0].evType
        invariant i <= arr.Length ==> (forall j :: 0 <= j <= i - 1 ==> arr[j].evType == arr[0].evType)
        {
            i := i + 1;
            //assert 0 < arr.Length ==> 
        }
        //assert forall i :: 0 <= i <= arr.Length - 1 ==> arr[i].evType == arr[0].evType;
        //assert forall i, j :: 0 <= i <= arr.Length - 1 && 0 <= j <= arr.Length - 1 ==> (arr[i].evType == arr[0].evType) && (arr[j].evType == arr[0].evType);
    }

    lemma GetNumActiveIsDistributive(a: seq<nat>, b: seq<nat>)
    requires forall i :: 0 <= i < |a| ==> a[i] in {0, 1}
    requires forall i :: 0 <= i < |b| ==> b[i] in {0, 1}
    ensures getNumActive(a + b) == getNumActive(a) + getNumActive(b)
    {
        if a == [] {
            assert a + b == b;
        } else {
            GetNumActiveIsDistributive(a[1..], b);
            assert a + b == [a[0]] + (a[1..] + b);
        }
    }
    
    // lemma SleepDecrementsNumActive(workers: seq<nat>, newWorkers: seq<nat>, idx: nat)
    // requires |workers| == |newWorkers|
    // requires 0 <= idx < |workers|
    // requires forall i :: 0 <= i < |workers| && i != idx ==> workers[i] == newWorkers[i]
    // requires workers[idx] == 1 ==> newWorkers[idx] == workers[idx] - 1
    // requires workers[idx] == 0 ==> newWorkers[idx] == workers[idx]
    // {

    // }

}