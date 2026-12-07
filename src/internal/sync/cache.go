// Copyright 2026 The Go Authors. All rights reserved.
// Use of this source code is governed by a BSD-style
// license that can be found in the LICENSE file.

package sync

// A Cache holds values its users can make again, so that what it holds is
// not program state: its users behave the same whether it holds what was
// stored in it so far or nothing, as long as no operation on it is in
// progress. An init image (go build -initimage) relies on that to start
// every Cache empty. So:
//   - what a user returns depends only on its arguments and on state that
//     does not change, not on what the Cache holds;
//   - a value made again can stand in for one made before, also where both
//     are in use; where identity matters, as for the types reflect makes at
//     run time, an image must not hold the value;
//   - a value stored before it is complete, such as a placeholder that a
//     recursive construction finds, is complete once the operation that
//     stored it is done.
//
// Its methods are those of sync.Map, and Lock and Unlock serialize users
// that need one value made at a time.
//
// The zero Cache is empty and ready to use. It must not be copied after
// first use.
type Cache struct {
	mu Mutex
	m  HashTrieMap[any, any]
}

// Load returns the value stored for key, if any.
func (c *Cache) Load(key any) (value any, ok bool) {
	return c.m.Load(key)
}

// LoadOrStore returns the value stored for key if there is one, and
// otherwise stores and returns value. The loaded result reports whether
// the value was there.
func (c *Cache) LoadOrStore(key, value any) (actual any, loaded bool) {
	return c.m.LoadOrStore(key, value)
}

// Store stores value for key.
func (c *Cache) Store(key, value any) {
	c.m.Store(key, value)
}

// Clear drops every entry.
func (c *Cache) Clear() {
	c.m.Clear()
}

// Lock locks c's mutex, which no other method uses.
func (c *Cache) Lock() {
	c.mu.Lock()
}

// Unlock unlocks c's mutex.
func (c *Cache) Unlock() {
	c.mu.Unlock()
}
